// Original Armor controller for battle.training Season 3.
(function () {
  "use strict";

  function makeNavigation(h) {
    const scale = 65536;
    const half = scale / 2;
    const width = h.map.width;
    const height = h.map.height;
    const size = width * height;
    const stride = [-1, 1, -width, width];
    const pass = new Uint8Array(size);
    const stepCost = new Uint8Array(size * 4);
    const heights = h.map.ground || h.map.heights;
    const speedByTile = new Int32Array(size);
    const clearance = new Uint8Array(size);
    const cosine = new Float64Array(4096);
    const sine = new Float64Array(4096);
    for (let angle = 0; angle < 4096; angle++) {
      cosine[angle] = Math.cos(angle * Math.PI / 2048);
      sine[angle] = Math.sin(angle * Math.PI / 2048);
    }

    for (let i = 0; i < size; i++) {
      speedByTile[i] = h.rules.terrainSpeed[h.map.terrain[i]] || 0;
      pass[i] = speedByTile[i] > 0 ? 1 : 0;
    }

    function cell(x, y) {
      const tx = x >> 16;
      const ty = y >> 16;
      return tx >= 0 && tx < width && ty >= 0 && ty < height ? ty * width + tx : -1;
    }

    function open(index) {
      return pass[index] === 1;
    }

    function center(index) {
      return [(index % width) * scale + half, Math.floor(index / width) * scale + half];
    }

    function neighbor(i, direction) {
      const x = i % width;
      if ((direction === 0 && x === 0) || (direction === 1 && x === width - 1)) return -1;
      return i + stride[direction];
    }

    for (let i = 0; i < size; i++) {
      if (!pass[i]) continue;
      for (let d = 0; d < 4; d++) {
        if (!pass[neighbor(i, d)]) clearance[i]++;
      }
    }

    // The reverse search pays the cost a vehicle would pay driving from j to i.
    for (let i = 0; i < size; i++) {
      if (!pass[i]) continue;
      for (let d = 0; d < 4; d++) {
        const j = neighbor(i, d);
        if (!pass[j]) continue;
        const uphill = Math.max(0, heights[i] - heights[j]);
        const base = 8 * scale / speedByTile[j] + 8 * scale / speedByTile[i];
        const cost = base / (1 - Math.min(0.55, uphill / 40)) + clearance[i] * 2;
        stepCost[i * 4 + d] = Math.min(127, Math.max(1, Math.round(cost)));
      }
    }

    function nearest(x, y) {
      const here = cell(x, y);
      if (pass[here]) return here;
      const tx = Math.max(0, Math.min(width - 1, x >> 16));
      const ty = Math.max(0, Math.min(height - 1, y >> 16));
      for (let radius = 1; radius <= 12; radius++) {
        let best = -1;
        let bestDistance = Infinity;
        for (let ry = Math.max(0, ty - radius); ry <= Math.min(height - 1, ty + radius); ry++) {
          for (let rx = Math.max(0, tx - radius); rx <= Math.min(width - 1, tx + radius); rx++) {
            const i = ry * width + rx;
            if (!pass[i]) continue;
            const dx = rx * scale + half - x;
            const dy = ry * scale + half - y;
            const distance = dx * dx + dy * dy;
            if (distance < bestDistance) {
              best = i;
              bestDistance = distance;
            }
          }
        }
        if (best >= 0) return best;
      }
      return -1;
    }

    function segment(x, y, tx, ty) {
      const from = cell(x, y);
      const to = cell(tx, ty);
      if (!pass[from] || !pass[to]) return false;
      if (from === to) return true;
      let col = x >> 16;
      let row = y >> 16;
      const lastCol = tx >> 16;
      const lastRow = ty >> 16;
      const dx = Math.abs(tx - x);
      const dy = Math.abs(ty - y);
      const sx = tx >= x ? 1 : -1;
      const sy = ty >= y ? 1 : -1;
      const verticalStep = sy * width;
      let edgeX = Math.abs((col + (sx > 0 ? 1 : 0)) * scale - x) * dy;
      let edgeY = Math.abs((row + (sy > 0 ? 1 : 0)) * scale - y) * dx;
      const deltaX = scale * dy;
      const deltaY = scale * dx;
      let tile = from;
      while (tile !== to) {
        if (row === lastRow || (col !== lastCol && edgeX < edgeY)) {
          col += sx;
          tile += sx;
          edgeX += deltaX;
        } else if (col === lastCol || edgeY < edgeX) {
          row += sy;
          tile += verticalStep;
          edgeY += deltaY;
        } else {
          // Tracing across a corner cannot squeeze between two touching walls.
          if (!pass[tile + sx] && !pass[tile + verticalStep]) return false;
          col += sx;
          row += sy;
          tile += sx + verticalStep;
          edgeX += deltaX;
          edgeY += deltaY;
        }
        if (!pass[tile]) return false;
      }
      return true;
    }

    function flow(goals) {
      const unreachable = 0x3fffffff;
      const cost = new Int32Array(size);
      const next = new Uint8Array(size);
      const heads = new Int32Array(128);
      const older = new Int32Array(size);
      const newer = new Int32Array(size);
      cost.fill(unreachable);
      heads.fill(-1);

      function insert(tile, score) {
        const bucket = score & 127;
        const head = heads[bucket];
        older[tile] = -1;
        newer[tile] = head;
        if (head >= 0) older[head] = tile;
        heads[bucket] = tile;
      }

      function remove(tile, score) {
        const previous = older[tile];
        const following = newer[tile];
        if (previous < 0) heads[score & 127] = following;
        else newer[previous] = following;
        if (following >= 0) older[following] = previous;
      }

      let queued = 0;
      for (const goal of goals) {
        const tile = nearest(goal[0], goal[1]);
        if (tile < 0 || cost[tile] === 0) continue;
        cost[tile] = 0;
        insert(tile, 0);
        queued++;
      }

      let current = 0;
      while (queued) {
        const tile = heads[current & 127];
        if (tile < 0) {
          current++;
          continue;
        }
        remove(tile, current);
        queued--;
        const offset = tile * 4;
        for (let d = 0; d < 4; d++) {
          const weight = stepCost[offset + d];
          if (!weight) continue;
          const j = tile + stride[d];
          const score = current + weight;
          if (score >= cost[j]) continue;
          if (cost[j] === unreachable) queued++;
          else remove(j, cost[j]);
          cost[j] = score;
          next[j] = (d ^ 1) + 1;
          insert(j, score);
        }
      }
      return { cost, next };
    }

    function distance(field, x, y) {
      const value = field.cost[cell(x, y)];
      return value < 0x3fffffff ? value / 16 : Infinity;
    }

    function waypoint(unit, target, field) {
      const dx = target[0] - unit.x;
      const dy = target[1] - unit.y;
      const direct = Math.max(Math.abs(dx), Math.abs(dy));
      if (direct <= 5 * scale && segment(unit.x, unit.y, target[0], target[1])) return target;
      if (field) {
        const tile = cell(unit.x, unit.y);
        let current = tile;
        let goal = -1;
        for (let steps = 0; steps < 9 && field.next[current]; steps++) {
          current += stride[field.next[current] - 1];
          const point = center(current);
          if (!segment(unit.x, unit.y, point[0], point[1])) break;
          goal = current;
        }
        if (goal >= 0) return center(goal);
      }

      const factor = direct > 7 * scale ? 7 * scale / direct : 1;
      const x = Math.round(unit.x + dx * factor);
      const y = Math.round(unit.y + dy * factor);
      if (segment(unit.x, unit.y, x, y)) return [x, y];

      let best = null;
      let bestScore = Infinity;
      const tile = cell(unit.x, unit.y);
      const col = tile % width;
      for (let ry = -2; ry <= 2; ry++) {
        for (let rx = -2; rx <= 2; rx++) {
          if ((!rx && !ry) || col + rx < 0 || col + rx >= width) continue;
          const candidate = tile + ry * width + rx;
          if (!pass[candidate]) continue;
          const point = center(candidate);
          const score = Math.hypot(target[0] - point[0], target[1] - point[1]);
          if (score >= bestScore || !segment(unit.x, unit.y, point[0], point[1])) continue;
          best = point;
          bestScore = score;
        }
      }
      return best;
    }

    function bypass(unit, point, friends, spec) {
      const dx = point[0] - unit.x;
      const dy = point[1] - unit.y;
      const length = Math.hypot(dx, dy);
      if (length < 1) return point;
      const ux = dx / length;
      const uy = dy / length;
      let obstacle = null;
      let obstacleRadius = 0;
      let nearestAhead = Math.min(length + half, 3.4 * scale);
      for (const friend of friends) {
        if (!friend.alive || friend.id === unit.id) continue;
        const other = h.rules.units[friend.kind];
        if (!other || Boolean(spec.air) !== Boolean(other.air)) continue;
        const rx = friend.x - unit.x;
        const ry = friend.y - unit.y;
        const along = rx * ux + ry * uy;
        const reach = spec.radius + other.radius + 0.12 * scale;
        if (along < -half || along > nearestAhead || Math.abs(rx * uy - ry * ux) > reach) continue;
        obstacle = friend;
        obstacleRadius = reach;
        nearestAhead = along;
      }
      if (!obstacle) return point;

      // Use the same side of travel for oncoming vehicles. If the verge is
      // closed, try the opposite side and then yield in the narrow lane.
      let best = null;
      let bestCost = Infinity;
      for (const flank of [1, -1]) {
        for (const ahead of [0.4, -0.75]) {
          const x = Math.round(obstacle.x + ux * scale * ahead - uy * obstacleRadius * 1.55 * flank);
          const y = Math.round(obstacle.y + uy * scale * ahead + ux * obstacleRadius * 1.55 * flank);
          if (!spec.air && !segment(unit.x, unit.y, x, y)) continue;
          const cx = x - unit.x;
          const cy = y - unit.y;
          const norm = cx * cx + cy * cy;
          if (norm < 1) continue;
          let clear = true;
          for (const friend of friends) {
            if (!friend.alive || friend.id === unit.id) continue;
            const other = h.rules.units[friend.kind];
            if (!other || Boolean(spec.air) !== Boolean(other.air)) continue;
            const rx = friend.x - unit.x;
            const ry = friend.y - unit.y;
            const progress = (rx * cx + ry * cy) / norm;
            if (progress <= 0 || progress > 1.35) continue;
            const margin = spec.radius + other.radius + 0.03 * scale;
            const end = Math.min(1, progress);
            if ((rx - cx * end) ** 2 + (ry - cy * end) ** 2 < margin * margin) {
              clear = false;
              break;
            }
          }
          const cost = norm + (flank < 0 ? scale * scale : 0) + (ahead < 0 ? scale * scale : 0);
          if (clear && cost < bestCost) {
            best = [x, y];
            bestCost = cost;
          }
        }
      }
      if (best) return best;
      const stopBefore = Math.max(0, nearestAhead - obstacleRadius);
      return [Math.round(unit.x + ux * stopBefore), Math.round(unit.y + uy * stopBefore)];
    }

    function move(unit, target, field, friends, options) {
      const spec = h.rules.units[unit.kind];
      const stop = options?.stop ?? 0.67;
      const dx = target[0] - unit.x;
      const dy = target[1] - unit.y;
      const targetDistance = Math.hypot(dx, dy);
      if (targetDistance < stop * scale) return { steer: 0, throttle: 0 };
      const original = spec.air ? target : waypoint(unit, target, field);
      if (!original) return { steer: 0, throttle: 0 };
      const path = bypass(unit, original, friends, spec);
      const px = path[0] - unit.x;
      const py = path[1] - unit.y;
      const range = Math.hypot(px, py);
      if (range < 0.15 * scale) return { steer: 0, throttle: 0 };

      const angle = Math.round(Math.atan2(py, px) * 2048 / Math.PI) & 4095;
      let error = ((angle - unit.heading + 2048) & 4095) - 2048;
      const reverse = options?.reverse && Math.abs(error) > 1170;
      if (reverse) error = ((error + 4096) & 4095) - 2048;
      const turn = Math.max(-spec.turnRate, Math.min(spec.turnRate, error));
      const steer = Math.max(-scale, Math.min(scale, Math.round(turn * scale / spec.turnRate)));
      const heading = (unit.heading + turn) & 4095;
      const alignment = Math.abs(error - turn);
      if (alignment > 370) return { steer, throttle: 0 };
      const forwardFraction = Math.min(options?.throttle ?? 1, 1) * (1 - alignment / 550);
      const speedFactor = spec.air ? 1 : speedByTile[cell(unit.x, unit.y)] / scale;
      const reverseFraction = reverse ? (h.rules.reverseSpeedFrac ?? scale) / scale : 1;
      const fullSpeed = spec.maxSpeed * speedFactor * reverseFraction;
      const arrival = range - (original === target && path === target ? stop * scale * 0.55 : 0.10 * scale);
      const safeSpeed = Math.sqrt(Math.max(0, 4 * spec.accel * arrival)) * 0.86;
      let fraction = Math.min(forwardFraction, safeSpeed / Math.max(1, fullSpeed));
      if (!spec.air && fraction > 0) {
        const speed = Math.max(Math.abs(unit.speed), fullSpeed * fraction * 0.7);
        const brakingRange = Math.max(0.35 * scale, speed * speed / (4 * spec.accel) + speed);
        const sign = reverse ? -1 : 1;
        const testX = Math.round(unit.x + cosine[heading] * brakingRange * sign);
        const testY = Math.round(unit.y + sine[heading] * brakingRange * sign);
        if (!segment(unit.x, unit.y, testX, testY)) {
          const noseX = Math.round(unit.x + cosine[heading] * 0.29 * scale * sign);
          const noseY = Math.round(unit.y + sine[heading] * 0.29 * scale * sign);
          fraction = segment(unit.x, unit.y, noseX, noseY) ? Math.min(0.27, fraction) : 0;
        }
      }
      return { steer, throttle: Math.round(scale * fraction * (reverse ? -1 : 1)) };
    }

    return { cell, open, center, segment, nearest, flow, distance, move };
  }

function makeWeapons(h) {
  const tile = 65536;
  const fullTurn = 4096;
  const radians = Math.PI * 2 / fullTurn;
  const { width, height, heights, terrain } = h.map;
  const ground = h.map.ground || heights;
  const rules = h.rules;
  const specs = rules.units;
  const maxX = width * tile - 1;
  const maxY = height * tile - 1;
  const arcs = h.map.ground && rules.urban?.arcApex;
  const tracks = new Map();
  const artilleryChecked = new Map();
  const recentShots = [];
  let friends = [];

  const index = (x, y) => (y >> 16) * width + (x >> 16);
  const bound = (value, low, high) => Math.max(low, Math.min(high, value));
  const norm = (value) => (value + 2048 & 4095) - 2048;
  const direction = (x, y) => Math.round(Math.atan2(y, x) / radians) & 4095;
  const squared = (x, y) => x * x + y * y;
  const length = (x, y) => Math.sqrt(squared(x, y));
  const inside = (x, y) => x >= 0 && y >= 0 && x <= maxX && y <= maxY;

  function advanceTracks(o, rivals) {
    while (recentShots.length && recentShots[0].tick + 140 < o.tick) recentShots.shift();
    for (const enemy of rivals) {
      const track = tracks.get(enemy.id);
      const speed = Math.abs(enemy.speed);
      const vx = enemy.vx ?? Math.cos(enemy.heading * radians) * enemy.speed;
      const vy = enemy.vy ?? Math.sin(enemy.heading * radians) * enemy.speed;
      if (!track || track.tick !== o.tick - 1) {
        tracks.set(enemy.id, { tick: o.tick, vx, vy, still: speed < 500 ? 1 : 0 });
      } else {
        track.tick = o.tick;
        track.vx = track.vx * 0.45 + vx * 0.55;
        track.vy = track.vy * 0.45 + vy * 0.55;
        track.still = speed < 550 ? track.still + 1 : 0;
      }
    }
  }

  // Traverse crossed tiles in order, testing the lowest elevation above each cell.
  function terrainLane(x, y, tx, ty, initial, final, forestLimit, arc = 0) {
    const dx = tx - x;
    const dy = ty - y;
    if (!inside(x, y) || !inside(tx, ty)) return false;
    let gx = x >> 16;
    let gy = y >> 16;
    const ex = tx >> 16;
    const ey = ty >> 16;
    let cell = gy * width + gx;
    const end = index(tx, ty);
    if (cell === end) return true;
    if (!arc && (terrain[cell] === 6 || heights[cell] > initial)) return false;
    const sx = dx > 0 ? 1 : -1;
    const sy = dy > 0 ? 1 : -1;
    const rowStep = sy * width;
    const stepX = dx === 0 ? Infinity : tile / Math.abs(dx);
    const stepY = dy === 0 ? Infinity : tile / Math.abs(dy);
    let crossX = gx === ex ? Infinity : ((gx + (dx > 0 ? 1 : 0)) * tile - x) / dx;
    let crossY = gy === ey ? Infinity : ((gy + (dy > 0 ? 1 : 0)) * tile - y) / dy;
    const dz = final - initial;
    let forest = 0;
    while (cell !== end) {
      const entry = Math.min(crossX, crossY);
      const zEntry = initial + dz * entry + arc * entry * (1 - entry);
      if (crossX === crossY) {
        const acrossX = cell + sx;
        const acrossY = cell + rowStep;
        if ((heights[acrossX] > zEntry || !arc && terrain[acrossX] === 6) &&
            (heights[acrossY] > zEntry || !arc && terrain[acrossY] === 6)) return false;
        cell += sx + rowStep;
        gx += sx;
        gy += sy;
        crossX = gx === ex ? Infinity : crossX + stepX;
        crossY = gy === ey ? Infinity : crossY + stepY;
      } else if (crossX < crossY) {
        cell += sx;
        gx += sx;
        crossX = gx === ex ? Infinity : crossX + stepX;
      } else {
        cell += rowStep;
        gy += sy;
        crossY = gy === ey ? Infinity : crossY + stepY;
      }
      if (arc && cell === end) return true;
      const exit = Math.min(1, crossX, crossY);
      const zExit = initial + dz * exit + arc * exit * (1 - exit);
      if (heights[cell] > Math.min(zEntry, zExit) || !arc && terrain[cell] === 6) return false;
      if (forestLimit && terrain[cell] === 1 && ++forest >= forestLimit) return false;
    }
    return true;
  }

  function directLane(unit, spec, x, y, tx, ty, gun) {
    const dx = tx - x;
    const dy = ty - y;
    const distance = length(dx, dy);
    const muzzle = spec.radius + 0.2 * tile;
    const startX = distance > muzzle ? Math.round(x + dx * muzzle / distance) : x;
    const startY = distance > muzzle ? Math.round(y + dy * muzzle / distance) : y;
    const initial = heights[index(x, y)] + spec.eyeHeight;
    const final = ground[index(tx, ty)] + 3;
    if (gun === spec.secondary) {
      const rayX = bound(Math.round(startX + dx * gun.maxRange / Math.max(1, distance)), 0, maxX);
      const rayY = bound(Math.round(startY + dy * gun.maxRange / Math.max(1, distance)), 0, maxY);
      const rayEnd = ground[index(rayX, rayY)] + 3;
      const elevation = initial + (rayEnd - initial) * Math.max(0, distance - muzzle) / gun.maxRange;
      if (elevation > heights[index(tx, ty)] + 8 && !unit.airTarget) return false;
      return terrainLane(startX, startY, tx, ty, initial, elevation, rules.forestStopsShellsAfter);
    }
    return terrainLane(startX, startY, tx, ty, initial, final, rules.forestStopsShellsAfter);
  }

  function clearShot(x, y, kind, enemy) {
    const spec = specs[kind];
    if (!spec || !enemy || !inside(x, y) || !inside(enemy.x, enemy.y)) return false;
    const gun = spec.gun;
    if (gun.lockTicks) return true;
    if (gun.mode === 'indirect') return artilleryLane(x, y, enemy.x, enemy.y, spec);
    if (gun.mode !== 'direct' || specs[enemy.kind]?.air && !gun.antiAir) return false;
    return directLane(enemy, spec, x, y, enemy.x, enemy.y, gun);
  }

  function artilleryLane(x, y, tx, ty, spec) {
    if (!arcs) return true;
    const initial = ground[index(x, y)] + spec.eyeHeight;
    const final = ground[index(tx, ty)];
    const apex = 4 * (arcs.base + arcs.perTile * Math.floor(length(tx - x, ty - y) / tile));
    return terrainLane(x, y, tx, ty, initial, final, 0, apex);
  }

  function directLead(x, y, spec, gun, enemy) {
    const track = tracks.get(enemy.id);
    // A contact normally advances once before this shell's first flight segment is resolved.
    const vx = track.vx;
    const vy = track.vy;
    const enemySpec = specs[enemy.kind];
    const dx = enemy.x - x;
    const dy = enemy.y - y;
    const muzzle = spec.radius + 0.2 * tile;
    let time = Math.max(1, Math.ceil((length(dx, dy) - muzzle) / gun.shellSpeed));
    time = Math.max(1, Math.ceil((length(dx + vx * time, dy + vy * time) - muzzle) / gun.shellSpeed));
    let tx = bound(Math.round(enemy.x + time * vx), 0, maxX);
    let ty = bound(Math.round(enemy.y + time * vy), 0, maxY);
    if (!enemySpec.air && !(rules.terrainSpeed[terrain[index(tx, ty)]] > 0)) {
      tx = enemy.x;
      ty = enemy.y;
    }
    return [tx, ty];
  }

  function friendlyRisk(shooter, gun, x, y, tx, ty, spread = 0) {
    if (!rules.friendlyFire) return false;
    const dx = tx - x;
    const dy = ty - y;
    const distance = length(dx, dy);
    if (!distance) return false;
    const ux = dx / distance;
    const uy = dy / distance;
    const muzzle = specs[shooter.kind].radius + 0.2 * tile;
    for (const ally of friends) {
      if (ally.id === shooter.id) continue;
      const allySpec = specs[ally.kind];
      if (allySpec.air && !gun.antiAir) continue;
      const fx = ally.x - x;
      const fy = ally.y - y;
      const proj = fx * ux + fy * uy;
      const radius = allySpec.radius + 0.19 * tile;
      if (proj < muzzle - radius || proj > distance + gun.splash + radius) continue;
      const ahead = Math.max(1, Math.ceil((proj - muzzle) / gun.shellSpeed));
      const vx = Math.cos(ally.heading * radians) * ally.speed;
      const vy = Math.sin(ally.heading * radians) * ally.speed;
      const side = fy * ux - fx * uy;
      const nextSide = side + (vy * ux - vx * uy) * ahead;
      const safety = radius + proj * (spread + 1) * radians;
      if (Math.abs(side) <= safety || Math.abs(nextSide) <= safety || side * nextSide < 0) return true;
      if (gun.splash && squared(ally.x + vx * ahead - tx, ally.y + vy * ahead - ty) <
          (gun.splash + Math.abs(ally.speed) * 2) ** 2) return true;
    }
    return false;
  }

  function estimateDamage(x, y, gun, enemy) {
    const spec = specs[enemy.kind];
    if (spec.air) return Math.round(gun.damage * (spec.damageTaken ?? tile) / tile);
    const heading = enemy.heading * radians;
    const dx = x - enemy.x;
    const dy = y - enemy.y;
    const face = (Math.cos(heading) * dx + Math.sin(heading) * dy) / Math.max(1, length(dx, dy));
    const armor = face >= 0.5 ? spec.armor[0] : face <= -0.5 ? spec.armor[2] : spec.armor[1];
    return Math.max(1, gun.damage - armor);
  }

  function rangeTo(x, y, tx, ty, gun) {
    const advantage = rules.heightAdvantage;
    if (advantage && ground[index(x, y)] - ground[index(tx, ty)] >= advantage.minDelta) {
      return gun.maxRange * advantage.rangeBonus / tile;
    }
    return gun.maxRange;
  }

  function directCandidate(unit, spec, enemy, gun) {
    const air = specs[enemy.kind].air;
    if (air && !gun.antiAir) return null;
    const distance = length(enemy.x - unit.x, enemy.y - unit.y);
    if (distance > gun.maxRange * 1.16 || distance < gun.minRange) return null;
    const point = directLead(unit.x, unit.y, spec, gun, enemy);
    const [tx, ty] = point;
    if (length(tx - unit.x, ty - unit.y) > rangeTo(unit.x, unit.y, tx, ty, gun) + spec.radius) return null;
    if (!directLane({ airTarget: air }, spec, unit.x, unit.y, tx, ty, gun)) return null;
    const damage = estimateDamage(unit.x, unit.y, gun, enemy);
    const blocked = friendlyRisk(unit, gun, unit.x, unit.y, tx, ty);
    const turning = Math.abs(norm(direction(tx - unit.x, ty - unit.y) - unit.turret));
    const reload = gun === spec.secondary ? unit.reload2 : unit.reload;
    const contribution = (blocked ? 0.15 : 1) * (1 + damage / 14) /
      (1 + turning / 950 + reload / 175 + distance / (65 * tile));
    return { target: enemy, gun, point, distance, damage, blocked, contribution };
  }

  function artilleryCandidate(o, unit, enemy, spec, rivals) {
    if (specs[enemy.kind].air || unit.reload > 1 || unit.ammo === 0) return null;
    const track = tracks.get(enemy.id);
    const gun = spec.gun;
    const distance = length(enemy.x - unit.x, enemy.y - unit.y);
    if (distance < gun.minRange - 2 * tile || distance > gun.maxRange + 2 * tile) return null;
    const closest = h.objectives.find((goal) => squared(goal.x - enemy.x, goal.y - enemy.y) < goal.radius ** 2);
    const slow = track.still >= 9 || Math.abs(enemy.speed) < 0.018 * tile;
    if (!slow && !closest && o.tick < rules.maxTicks - 400) return null;
    const forecast = slow ? 0 : Math.min(32, rules.tickHz + distance / tile / 2);
    let tx = bound(Math.round(enemy.x + forecast * track.vx), 0, maxX);
    let ty = bound(Math.round(enemy.y + forecast * track.vy), 0, maxY);
    if (!(rules.terrainSpeed[terrain[index(tx, ty)]] > 0)) {
      tx = enemy.x;
      ty = enemy.y;
    }
    const projectedRange = length(tx - unit.x, ty - unit.y);
    if (projectedRange < gun.minRange + 0.2 * tile || projectedRange > gun.maxRange - 0.2 * tile) return null;
    if (!artilleryLane(unit.x, unit.y, tx, ty, spec)) return null;
    const safeRadius = gun.splash + gun.dispersion * projectedRange / gun.maxRange + 0.6 * tile;
    for (const ally of friends) {
      if (squared(ally.x - tx, ally.y - ty) < safeRadius ** 2) return null;
      const ahead = Math.min(20, rules.tickHz);
      const aim = ally.heading * radians;
      if (squared(ally.x + ahead * ally.speed * Math.cos(aim) - tx,
          ally.y + ahead * ally.speed * Math.sin(aim) - ty) < safeRadius ** 2) return null;
    }
    let neighbors = 0;
    for (const other of rivals) {
      if (enemy.id !== other.id && squared(other.x - tx, other.y - ty) < (gun.splash * 0.94) ** 2) neighbors++;
    }
    let pending = false;
    for (const shot of recentShots) {
      if (shot.artillery && o.tick - shot.tick < shot.flight && squared(shot.x - tx, shot.y - ty) < gun.splash ** 2) {
        pending = true;
        break;
      }
    }
    const damage = Math.max(1, gun.damage * 0.82 - specs[enemy.kind].armor[1]);
    const contribution = (slow ? 2.8 : 1.4) + (closest ? 0.45 : 0) + neighbors * 0.85 - (pending ? 2.4 : 0);
    if (contribution < 1.15) return null;
    return { target: enemy, gun, point: [tx, ty], distance, damage, contribution, artillery: true };
  }

  function lockCandidate(unit, spec, enemy) {
    const gun = spec.gun;
    if (unit.ammo === 0) return null;
    const distance = length(enemy.x - unit.x, enemy.y - unit.y);
    if (distance < gun.minRange - tile || distance > gun.maxRange + 2 * tile) return null;
    const persistent = unit.lockTarget === enemy.id ? 1 + unit.lockTicks / gun.lockTicks : 0;
    const damage = estimateDamage(unit.x, unit.y, gun, enemy);
    return { target: enemy, gun, point: [enemy.x, enemy.y], distance, damage, contribution: 2.2 + persistent, lock: true };
  }

  function plan(o, alive, rivals) {
    const plans = Object.create(null);
    friends = alive;
    if (!rivals.length) return plans;
    advanceTracks(o, rivals);
    const scoring = new Map();
    const health = new Map();
    const choices = new Map();
    for (const enemy of rivals) {
      const spec = specs[enemy.kind];
      const hp = spec.hp * Math.max(0.0625, enemy.hpFrac / tile);
      let value = enemy.kind === 'artillery' || enemy.kind === 'missile' ? 0.7 : 0;
      for (const objective of o.objectives) {
        if (squared(enemy.x - objective.x, enemy.y - objective.y) <= objective.radius ** 2) {
          value += Math.min(0.75, objective.weight * 0.20);
        }
      }
      scoring.set(enemy.id, value);
      health.set(enemy.id, hp);
    }
    for (const unit of alive) {
      const spec = specs[unit.kind];
      const usable = [];
      choices.set(unit.id, usable);
      const canCheckArtillery = o.tick >= (artilleryChecked.get(unit.id) ?? 0);
      if (spec.gun.mode === 'indirect' && canCheckArtillery) artilleryChecked.set(unit.id, o.tick + 3);
      for (const enemy of rivals) {
        let candidate = null;
        if (spec.gun.lockTicks) candidate = lockCandidate(unit, spec, enemy);
        else if (spec.gun.mode === 'indirect' && canCheckArtillery) candidate = artilleryCandidate(o, unit, enemy, spec, rivals);
        else if (spec.gun.mode === 'direct' && unit.ammo !== 0) candidate = directCandidate(unit, spec, enemy, spec.gun);
        if (!candidate && spec.secondary) candidate = directCandidate(unit, spec, enemy, spec.secondary);
        if (!candidate) continue;
        usable.push(candidate);
        const hp = health.get(enemy.id);
        const killChance = Math.min(1, candidate.damage / hp);
        scoring.set(enemy.id, scoring.get(enemy.id) + candidate.contribution * (0.52 + 0.8 * killChance));
      }
    }
    for (const unit of alive) {
      const spec = specs[unit.kind];
      let chosen = null;
      let quality = -Infinity;
      for (const option of choices.get(unit.id)) {
        const hp = health.get(option.target.id);
        const hits = option.damage / hp;
        const reload = option.gun === spec.secondary ? unit.reload2 : unit.reload;
        let grade = option.contribution + scoring.get(option.target.id) * 0.6 + Math.min(1, hits) * 1.45;
        if (option.blocked) grade -= 3.3;
        for (const shot of recentShots) {
          if (!shot.artillery && shot.target === option.target.id && o.tick - shot.tick < shot.flight && shot.damage >= hp + 4) {
            grade -= reload <= 1 ? 1.85 : 0.6;
          }
        }
        if (grade > quality) {
          quality = grade;
          chosen = option;
        }
      }
      if (!chosen) continue;
      const { target, point, gun, distance, blocked } = chosen;
      const order = {};
      let halt = false;
      if (chosen.artillery) {
        order.fire = point;
      } else if (chosen.lock) {
        order.target = target.id;
        if (unit.reload <= 1 && unit.lockTarget === target.id && unit.lockTicks >= gun.lockTicks - 1 &&
            distance > gun.minRange + 0.45 * tile && distance < gun.maxRange - 0.45 * tile) order.fire = true;
      } else {
        if (!spec.fixedGun) order.aimAt = point;
        const reload = gun === spec.secondary ? unit.reload2 : unit.reload;
        const brakeTicks = Math.ceil(Math.abs(unit.speed) / (2 * spec.accel));
        const useful = chosen.damage >= 3 || target.hpFrac <= tile / 8;
        const scoutNear = unit.kind === 'scout' && distance < 9 * tile;
        halt = !blocked && useful && reload <= Math.min(27, brakeTicks + (scoutNear ? 2 : 5));
      }
      plans[unit.id] = { ...chosen, order, halt, quality };
    }
    return plans;
  }

  function finish(o, unit, attack, movement) {
    if (!attack) return {};
    const spec = specs[unit.kind];
    const { target, gun, order } = attack;
    if (attack.artillery) {
      const flight = Math.round(2 * rules.tickHz + attack.distance / tile * rules.tickHz / 20);
      recentShots.push({ tick: o.tick, artillery: true, x: attack.point[0], y: attack.point[1], flight });
      return order;
    }
    if (attack.lock) return order;
    const secondary = gun === spec.secondary;
    if ((secondary ? unit.reload2 : unit.reload) > 1 || attack.blocked || o.tick < (rules.weaponsFreeAt ?? 0)) return order;
    const steer = o.canMove ? movement?.steer || 0 : 0;
    const throttle = o.canMove ? movement?.throttle || 0 : 0;
    const rotation = Math.trunc(steer * spec.turnRate / tile);
    const heading = unit.heading + rotation & 4095;
    let speed = unit.speed;
    if (!throttle) speed = Math.sign(speed) * Math.max(0, Math.abs(speed) - 2 * spec.accel);
    else if (!unit.blocked) speed += Math.sign(throttle) * spec.accel * 0.7;
    if (unit.stunnedUntil > o.tick) speed = 0;
    let x = unit.x + Math.trunc(speed * Math.cos(heading * radians));
    let y = unit.y + Math.trunc(speed * Math.sin(heading * radians));
    if (!inside(x, y) || !(rules.terrainSpeed[terrain[index(x, y)]] > 0)) {
      x = unit.x;
      y = unit.y;
    }
    const point = x === unit.x && y === unit.y ? attack.point : directLead(x, y, spec, gun, target);
    const [tx, ty] = point;
    const distance = length(tx - x, ty - y);
    const wanted = direction(tx - x, ty - y);
    const before = norm(direction(tx - unit.x, ty - unit.y) - unit.turret);
    const slew = spec.fixedGun ? 0 : bound(before, -spec.turretRate, spec.turretRate);
    const follows = unit.kind === 'scout' || spec.gun.mode !== 'direct' || spec.fixedGun;
    const after = unit.turret + slew + (follows ? rotation : 0);
    const error = Math.abs(norm(wanted - after));
    const spread = Math.round((gun.moveDispersion || 0) * Math.min(1, Math.max(Math.abs(speed) / spec.maxSpeed, Math.abs(steer) / (2 * tile))));
    const radius = specs[target.kind].radius + 0.14 * tile;
    const result = spec.fixedGun ? {} : { aimAt: point };
    const barrelError = (error + spread * 0.57 + 1.6) * radians * Math.max(1, distance - spec.radius);
    if (barrelError > radius * (unit.kind === 'mbt' ? 0.75 : 0.88) || error > gun.aimTolerance - 3) return result;
    if (distance > rangeTo(x, y, tx, ty, gun) + spec.radius || friendlyRisk(unit, gun, x, y, tx, ty, spread)) return result;
    if (index(x, y) !== index(unit.x, unit.y) || index(tx, ty) !== index(attack.point[0], attack.point[1])) {
      if (!directLane({ airTarget: specs[target.kind].air }, spec, x, y, tx, ty, gun)) return result;
    }
    result.fire = secondary ? true : point;
    const flight = Math.max(1, Math.ceil(distance / gun.shellSpeed));
    recentShots.push({ tick: o.tick, target: target.id, damage: attack.damage, flight });
    return result;
  }

  return { plan, finish, clearShot };
}

  const FP = 65536;
  const sq = n => n * n;
  const range = (a, b) => Math.hypot(a.x - b.x, a.y - b.y) / FP;
  const direction = (x, y) => Math.atan2(y, x);
  const offset = (point, angle, distance) => [
    Math.round(point.x + Math.cos(angle) * distance * FP),
    Math.round(point.y + Math.sin(angle) * distance * FP)
  ];
  const stopped = { steer: 0, throttle: 0 };

  const draftOrder = {
    nature: ["mbt", "mbt", "artillery"],
    city: ["mbt", "mbt", "mbt"],
    bridge: ["mbt", "mbt", "mbt"]
  };

  globalThis.controller = {
    draft(h) {
      const proposal = draftOrder[h.map.family] || draftOrder.nature;
      const d = h.draft;
      if (proposal.length < d.min || proposal.length > d.max) return d.default;
      let points = 0;
      for (const kind of proposal) {
        if (!d.roster.includes(kind)) return d.default;
        points += d.costs[kind];
      }
      return points <= d.budget ? proposal.slice() : d.default;
    },
    hello(h) {
      battle = prepare(h);
    },
    tick(o) {
      return command(battle, o);
    }
  };

  let battle;

  function prepare(h) {
    const nav = makeNavigation(h);
    const weapons = makeWeapons(h);
    const [sx, sy] = h.map.spawns[h.side];
    const spawn = [(sx + 0.5) * FP, (sy + 0.5) * FP];
    const home = { x: spawn[0], y: spawn[1] };
    const mid = { x: h.map.width * FP / 2, y: h.map.height * FP / 2 };
    const sites = h.objectives.map((objective, index) => {
      const center = objective.x === mid.x && objective.y === mid.y;
      const entrance = direction(home.x - objective.x, home.y - objective.y);
      const position = offset(objective, entrance, center ? 1.8 : 0.8);
      const goal = parkingTile(h, nav, position, 5, objective) || position;
      return { ...objective, index, center, goal, field: nav.flow([goal]), entrance };
    });
    let center = sites.find(site => site.center);
    if (!center) center = sites.reduce((a, b) => a.weight >= b.weight ? a : b);
    const wings = sites.filter(site => site !== center);
    wings.sort((a, b) => routeLength(nav, a, home) - routeLength(nav, b, home));
    const near = wings[0] || center;
    const far = wings[wings.length - 1] || center;
    const retreat = { goal: spawn, field: nav.flow([spawn]) };
    const reservePoint = offset(center, center.entrance + 0.15, 19);
    const artilleryGoal = h.units.some(unit => unit.kind === "artillery")
      ? parkingTile(h, nav, reservePoint, 8) : null;
    const artillery = artilleryGoal && { goal: artilleryGoal, field: nav.flow([artilleryGoal]) };
    const records = {};
    for (const unit of h.units) {
      records[unit.id] = { hp: unit.hp, hitTick: -500, fleeing: false, lane: 0, site: near };
    }
    const centerCrew = h.units.filter(unit => unit.kind !== "artillery" && !h.rules.units[unit.kind].air);
    centerCrew.forEach((unit, index) => {
      records[unit.id].lane = index % 2 === 0 ? -1 : 1;
    });
    return {
      h, nav, weapons, home, center, near, far, retreat, artillery,
      records, lastSeen: {}, lastAssignment: -1000
    };
  }

  function parkingTile(h, nav, wanted, search, objective) {
    const width = h.map.width;
    const height = h.map.height;
    const cx = Math.floor(wanted[0] / FP);
    const cy = Math.floor(wanted[1] / FP);
    let best;
    let cost = Infinity;
    for (let y = Math.max(1, cy - search); y <= Math.min(height - 2, cy + search); y++) {
      for (let x = Math.max(1, cx - search); x <= Math.min(width - 2, cx + search); x++) {
        const cell = y * width + x;
        if (!nav.open(cell)) continue;
        const px = (x + 0.5) * FP;
        const py = (y + 0.5) * FP;
        if (objective && sq(px - objective.x) + sq(py - objective.y) >= sq(objective.radius - FP * 0.55)) continue;
        const walls = !nav.open(cell - 1) + !nav.open(cell + 1) +
          !nav.open(cell - width) + !nav.open(cell + width);
        const error = Math.hypot(px - wanted[0], py - wanted[1]) / FP;
        const ground = h.rules.terrainSpeed[h.map.terrain[cell]];
        const value = error + 0.36 * walls + (ground < FP ? 0.38 : 0);
        if (value < cost) {
          cost = value;
          best = [px, py];
        }
      }
    }
    return best;
  }

  function routeLength(nav, site, unit) {
    const distance = nav.distance(site.field, unit.x, unit.y);
    return Number.isFinite(distance) && distance < 10000 ? distance : 250 + range(site, unit);
  }

  function visibleRivals(b, o) {
    const contacts = [];
    const active = {};
    for (const contact of o.contacts) {
      const last = b.lastSeen[contact.id];
      const history = last && o.tick - last.tick;
      let vx = 0;
      let vy = 0;
      if (history > 0 && history <= 4) {
        const speedX = (contact.x - last.x) / history;
        const speedY = (contact.y - last.y) / history;
        vx = speedX * 0.72 + last.vx * 0.28;
        vy = speedY * 0.72 + last.vy * 0.28;
      } else if (contact.speed) {
        const angle = contact.heading * Math.PI / 2048;
        vx = Math.cos(angle) * contact.speed;
        vy = Math.sin(angle) * contact.speed;
      }
      const current = { ...contact, tick: o.tick, vx, vy };
      active[contact.id] = current;
      contacts.push(current);
    }
    for (const id in b.lastSeen) {
      if (!active[id] && o.tick - b.lastSeen[id].tick < 220) active[id] = b.lastSeen[id];
    }
    b.lastSeen = active;
    return contacts;
  }

  function command(b, o) {
    if (!o.canMove) return { units: [] };
    const friends = o.units.filter(unit => unit.alive);
    const rivals = visibleRivals(b, o);
    const plans = b.weapons.plan(o, friends, rivals);
    for (const unit of friends) {
      const state = b.records[unit.id];
      const damage = state.hp - unit.hp;
      if (damage > 0) {
        state.hitTick = o.tick;
        if (damage >= 44 && unit.kind === "mbt" && unit.hp <= 118 &&
            (!plans[unit.id] || plans[unit.id].blocked || damage >= 48)) {
          state.coverUntil = o.tick + (unit.hp <= 65 ? 148 : 95);
          state.cover = null;
        }
      }
      state.hp = unit.hp;
    }
    if (o.tick - b.lastAssignment >= 25 || friends.length !== b.lastAlive) {
      assignPosts(b, o, friends, rivals);
      b.lastAssignment = o.tick;
      b.lastAlive = friends.length;
    }
    return { units: friends.map(unit => orderUnit(b, o, unit, friends, rivals, plans[unit.id])) };
  }

  function assignPosts(b, o, friends, rivals) {
    const ground = friends.filter(unit => !b.h.rules.units[unit.kind].air);
    const available = ground.filter(unit => unit.kind !== "artillery");
    if (!available.length) return;

    const centreState = o.objectives[b.center.index];
    const wingState = o.objectives[b.near.index];
    const activeCenter = o.tick >= (b.h.rules.objectives?.centreOpensAt || 0);
    const ahead = o.score[o.side] - o.score[1 - o.side];
    const hold = activeCenter && centreState.owner === o.side;
    const desperate = o.tick > b.h.rules.maxTicks * 0.77 && ahead < -500;
    const progress = new Set();
    const choose = (site, cost) => {
      let best;
      let value = Infinity;
      for (const unit of available) {
        if (progress.has(unit.id)) continue;
        const score = cost(unit, routeLength(b.nav, site, unit));
        if (score < value) {
          value = score;
          best = unit;
        }
      }
      if (best) {
        progress.add(best.id);
        b.records[best.id].site = site;
      }
      return best;
    };

    if (!desperate && available.length > 1 && b.near !== b.center) {
      choose(b.near, (unit, distance) => distance * (unit.kind === "scout" ? 0.70 : 1) +
        (unit.kind === "mbt" ? 22 : unit.kind === "apc" ? -15 : 0) +
        (wingState.owner === o.side && b.records[unit.id].site === b.near ? -11 : 0));
    }

    if (available.length >= 4 && b.far !== b.near) {
      const farSeemsOpen = !rivals.some(enemy => enemy.kind !== "drone" && range(enemy, b.far) < 14);
      const spare = o.tick < 950 || hold || (farSeemsOpen && available.length >= 4) ||
        (centreState.state === "contested" && ahead <= 50 && farSeemsOpen);
      if (spare) {
        choose(b.far, (unit, distance) => distance * (unit.kind === "scout" ? 0.64 : 1) +
          (unit.kind === "mbt" ? 85 : unit.kind === "apc" ? 22 : 8) +
          (b.records[unit.id].site === b.far ? -13 : 0));
      }
    }

    for (const unit of available) {
      if (!progress.has(unit.id)) b.records[unit.id].site = b.center;
    }

    if (available.length === 1) {
      const unit = available[0];
      const inCenter = range(unit, b.center) < b.center.radius / FP;
      const inNear = wingState.owner === o.side && range(unit, b.near) < b.near.radius / FP;
      const canWait = !desperate && ahead > 450 && inNear && centreState.owner !== 1 - o.side;
      if (!inCenter && canWait) b.records[unit.id].site = b.near;
    }
  }

  function orderUnit(b, o, unit, friends, rivals, plan) {
    const attack = movement(b, o, unit, friends, rivals, plan);
    const steer = o.canMove ? attack.steer : 0;
    const throttle = o.canMove ? attack.throttle : 0;
    const drive = { steer, throttle };
    return { id: unit.id, ...drive, ...b.weapons.finish(o, unit, plan, drive) };
  }

  function movement(b, o, unit, friends, rivals, plan) {
    if (!o.canMove || unit.stunnedUntil > o.tick) return stopped;
    const state = b.records[unit.id];
    const site = state.site;
    const nav = b.nav;
    const spec = b.h.rules.units[unit.kind];
    const nearest = closestGround(unit, rivals);
    const hostile = nearest && range(unit, nearest);
    const firingLane = plan?.quality > 0 && !plan.blocked;
    const scoreLead = o.score[o.side] - o.score[1 - o.side];
    const incoming = evadeImpact(b, o, unit, friends);
    if (incoming) return incoming;

    if (unit.kind === "artillery") {
      return advanceArtillery(b, o, unit, friends, nearest, plan);
    }

    if (state.coverUntil > o.tick && (!firingLane || unit.hp <= 65) &&
        !(firingLane && unit.reload < 4 && hostile < 13)) {
      if (state.cover) {
        return nav.move(unit, state.cover, null, friends, { reverse: true, stop: 0.45 });
      }
      return nav.move(unit, b.retreat.goal, b.retreat.field, friends, { reverse: true, stop: 1.4 });
    }

    if (unit.kind === "scout" && nearest && friends.length <= 2 && scoreLead > 1300 &&
        hostile < 12 && (unit.hp < 40 || nearest.kind === "mbt")) {
      const retreat = sideStep(b, unit, nearest, 4.5, friends);
      if (retreat) return retreat;
    }

    if (unit.kind === "mbt") {
      const alone = !friends.some(ally => ally.id !== unit.id && range(ally, unit) < 17 && ally.kind !== "artillery");
      const underFire = nearest && hostile < 15 && o.tick - state.hitTick < 85;
      if (unit.hp <= 27 && alone && underFire && !plan?.order?.fire) {
        state.fleeing = true;
      } else if (!underFire || unit.ammo > 0 && (unit.reload < 14 || !alone)) {
        state.fleeing = false;
      }
      if (state.fleeing) {
        const retreat = offset(unit, direction(b.home.x - unit.x, b.home.y - unit.y), 4);
        if (nav.segment(unit.x, unit.y, retreat[0], retreat[1])) {
          return nav.move(unit, retreat, null, friends, { reverse: true, stop: 0.25 });
        }
        return nav.move(unit, b.retreat.goal, b.retreat.field, friends, { reverse: true, stop: 1.4 });
      }
    }

    if (unit.ammo === 0 && unit.kind === "mbt" && o.tick < b.h.rules.maxTicks - 700) {
      if (friends.some(other => other.id !== unit.id && other.kind === "mbt" && other.ammo > 1) ||
          (hostile && hostile < 18)) {
        return nav.move(unit, b.retreat.goal, b.retreat.field, friends, { stop: 1.6 });
      }
    }

    const radius = site.radius / FP;
    const currentDistance = range(site, unit);
    const occupying = currentDistance < radius - 0.35;
    const invasion = nearest && range(site, nearest) < radius + 1;
    const holding = o.objectives[site.index].owner === o.side;
    const opening = o.tick < (b.h.rules.objectives?.centreOpensAt || 0);
    const supportsFight = site === b.center || invasion || hostile < 10 || (occupying && hostile < 17);
    if (plan?.halt && (supportsFight || (occupying && holding))) return stopped;

    if (nearest && hostile < 11 && unit.kind === "scout" && nearest.kind === "mbt" &&
        (unit.hp < 32 || site === b.far) && !occupying) {
      const evade = sideStep(b, unit, nearest, 2.6, friends);
      if (evade) return evade;
    }

    if (occupying) {
      if (site !== b.center || !nearest) {
        const target = positionAtSite(b, unit, site);
        return nav.move(unit, target, site.field, friends, { stop: 0.65 });
      }
      if (firingLane || (holding && !invasion) || (opening && !invasion)) return stopped;
      if (nearest && takeoverNeeded(b, o, site) && hostile < 20) {
        const seek = attackRoute(b, o, unit, nearest, friends, site);
        if (seek) return seek;
      }
      return stopped;
    }

    if (nearest && unit.kind === "mbt" && hostile < 16 && supportsFight &&
        (currentDistance < radius + 12 || hostile < 9) && !firingLane) {
      const seek = attackRoute(b, o, unit, nearest, friends, site);
      if (seek) return seek;
    }

    if (spec.air) {
      const spot = offset(b.center, b.center.entrance, 8);
      return nav.move(unit, spot, null, friends, { stop: 2 });
    }
    const target = positionAtSite(b, unit, site);
    return nav.move(unit, target, site.field, friends, { stop: 0.65 });
  }

  function closestGround(unit, rivals) {
    let target;
    let best = Infinity;
    for (const rival of rivals) {
      if (rival.kind === "drone") continue;
      const distance = sq(rival.x - unit.x) + sq(rival.y - unit.y);
      if (distance < best) {
        target = rival;
        best = distance;
      }
    }
    return target;
  }

  function positionAtSite(b, unit, site) {
    if (site !== b.center) return site.goal;
    const lane = b.records[unit.id].lane;
    const candidate = offset(
      { x: site.goal[0], y: site.goal[1] }, site.entrance + lane * Math.PI / 2, 1.75
    );
    if (sq(site.x - candidate[0]) + sq(site.y - candidate[1]) < sq(site.radius - FP) &&
        b.nav.open(b.nav.cell(candidate[0], candidate[1])) &&
        b.nav.segment(unit.x, unit.y, candidate[0], candidate[1])) return candidate;
    return site.goal;
  }

  function takeoverNeeded(b, o, site) {
    if (o.objectives[site.index].state !== "contested") return true;
    const gap = o.score[o.side] - o.score[1 - o.side];
    return gap < 500 || o.tick < 2000;
  }

  function advanceArtillery(b, o, unit, friends, enemy, plan) {
    const nav = b.nav;
    const distance = enemy ? range(unit, enemy) : Infinity;
    const gun = b.h.rules.units.artillery.gun;
    if (distance < gun.minRange / FP + 2) {
      const retreat = sideStep(b, unit, enemy, 4, friends);
      if (retreat) return retreat;
      return nav.move(unit, b.retreat.goal, b.retreat.field, friends, { reverse: true, stop: 1 });
    }
    if (unit.ammo === 0) {
      return nav.move(unit, b.retreat.goal, b.retreat.field, friends, { stop: 1.7 });
    }
    const site = b.artillery || b.near;
    if (plan?.quality > 0 && distance < 42) return stopped;
    if (b.h.rules.maxTicks - o.tick < 950 && o.score[o.side] < o.score[1 - o.side] &&
        friends.filter(friend => friend.kind !== "artillery").length < 2 && !enemy) {
      return nav.move(unit, b.center.goal, b.center.field, friends, { stop: 1.2 });
    }
    return nav.move(unit, site.goal, site.field, friends, { stop: 0.9 });
  }

  function attackRoute(b, o, unit, enemy, friends, site) {
    const state = b.records[unit.id];
    if (o.tick >= (state.nextProbe || 0) || state.probeEnemy !== enemy.id) {
      state.nextProbe = o.tick + 12;
      state.probeEnemy = enemy.id;
      state.probe = null;
      const heading = direction(enemy.x - unit.x, enemy.y - unit.y);
      const radius = site.radius / FP;
      const mustContest = range(unit, site) < radius - 0.2;
      let best = -Infinity;
      for (const turn of [0.85, -0.85, 0.45, -0.45, 0, 1.5, -1.5]) {
        const target = offset(unit, heading + turn, 3.0);
        if (mustContest && sq(site.x - target[0]) + sq(site.y - target[1]) > sq(site.radius - FP * 0.35)) continue;
        if (!b.nav.segment(unit.x, unit.y, target[0], target[1])) continue;
        if (!b.weapons.clearShot(target[0], target[1], unit.kind, enemy)) continue;
        let quality = 7 - Math.abs(turn) * 0.7;
        for (const ally of friends) {
          if (ally.id !== unit.id && sq(ally.x - target[0]) + sq(ally.y - target[1]) < sq(FP * 2)) quality -= 5;
        }
        if (quality > best) {
          best = quality;
          state.probe = target;
        }
      }
    }
    if (!state.probe) return null;
    return b.nav.move(unit, state.probe, null, friends, { stop: 0.45 });
  }

  function coverPosition(b, unit, enemy, friends) {
    const heading = direction(b.home.x - unit.x, b.home.y - unit.y);
    const aim = enemy || { x: b.center.x, y: b.center.y, kind: "mbt" };
    let best;
    let score = -Infinity;
    for (const turn of [-0.65, 0.65, -1.1, 1.1, 0, -0.32, 0.32]) {
      for (const step of [8, 5, 3]) {
        const position = offset(unit, heading + turn, step);
        if (!b.nav.segment(unit.x, unit.y, position[0], position[1])) continue;
        const x = position[0];
        const y = position[1];
        let grade = step * 0.28 + Math.cos(turn) * 2;
        if (!b.weapons.clearShot(x, y, unit.kind, aim)) grade += 4;
        if (enemy) grade += 0.2 * (Math.hypot(aim.x - x, aim.y - y) / FP - range(unit, enemy));
        for (const ally of friends) {
          const d = Math.hypot(ally.x - x, ally.y - y) / FP;
          if (ally.id !== unit.id && d < 7) grade += d < 1.6 ? -3 : 0.65;
        }
        if (grade > score) {
          score = grade;
          best = position;
        }
      }
    }
    return best;
  }

  function sideStep(b, unit, threat, distance, friends) {
    const heading = direction(unit.x - threat.x, unit.y - threat.y);
    for (const turn of [0, 0.65, -0.65, 1.2, -1.2]) {
      const target = offset(unit, heading + turn, distance);
      if (!b.nav.segment(unit.x, unit.y, target[0], target[1])) continue;
      return b.nav.move(unit, target, null, friends, { reverse: true, stop: 0.4 });
    }
    return null;
  }

  function evadeImpact(b, o, unit, friends) {
    for (const shell of o.incoming) {
      if (shell.ticks < 6 || range(unit, shell) > 3.8) continue;
      const dodge = sideStep(b, unit, shell, 3.8, friends);
      if (dodge) return dodge;
    }
    return null;
  }
})();
