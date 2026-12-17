// Exercise the offline calculator against known routes and an exhaustive
// facing sweep for the rejected 1201 -> 1191 -> 1037 -> 1189 order.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const page = path.resolve(__dirname,"../../../../build/pss-tyler/wall-orders.html");
const html = fs.readFileSync(page,"utf8");
const elements = Object.fromEntries(Array.from(html.matchAll(/ id="([^"]+)"/g),([_,k])=>[k,{value:""}]));
elements.speed.value="377";
const code=html.match(/<script>([\s\S]+?)<\/script>/)[1];
const calc = Function("document",code+"; return {orderOf,search,rows,draw};")({getElementById:k=>elements[k]});
assert.equal(Object.keys(calc.rows).length,606);
for(const [id,expected] of [[0,3910],[1,1130],[3,-7408]]) {
    elements["example"+id].onclick();
    assert.ok(elements.verdict.innerHTML.includes("first facing +"+expected) ||
              elements.verdict.innerHTML.includes("first facing "+expected));
}
for(const [x,y] of [[0,1130],[0,1129],[-32044,-7408],[-32044,-7394],[-32045,-7394],[-32045,-7408]]){
    assert.deepEqual(calc.search(x,y),{one:[],two:[]});
}
elements.known.onclick();
assert.match(elements.results.innerHTML,/1189/);
assert(calc.search(1130,2662).two.some(s=>s.includes("1135")&&s.includes("1009")));
elements.example2.onclick();
assert.match(elements.verdict.innerHTML,/Glancing contact at 1201/);
elements.find.value="997";
elements.speed.value="360";
calc.draw();
assert.match(elements.walls.innerHTML,/341.+329.+326/);
elements.order.value="1041 99999";
calc.draw();
assert.equal(elements.turns.innerHTML,"");
for(let h=-16337;h<=-7792;h++){
    for(const r of [h,h+32768]){
        assert(!calc.orderOf([1201,1191,1037,1189],r).every(t=>t.ok));
    }
}
console.log("OK: 606 rows, four examples, filtering, bad input, both signs in the excluded sector.");
