import Init
namespace RealKFull
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def scale := 10^13
def partialLog (a b : Nat) : Nat :=
  (List.range 13).foldl (fun s i =>
    let j := 2*i+1
    s + 2*scale*(a-b)^j / (j*(a+b)^j)) 0

def scaledSeries (a b e : Nat) :=
  partialLog a (b*2^e) + e * partialLog 2 1

def lo (a b e : Nat) := scaledSeries a b e / 100000
def up (a b e : Nat) := lo a b e + 1
def ltwo := lo 2 1 0
def utwo := up 2 1 0
def lthree := lo 3 1 1
def uthree := up 3 1 1

def logCert (a b e floor : Nat) : Bool :=
  let d := b*2^e
  let l := scaledSeries a b e
  decide (0 < b ∧ d ≤ a ∧ a ≤ 2*d ∧ lo a b e = floor ∧
    floor*100000 < l ∧ l + (e+1)*14 < up a b e*100000)

theorem tailBound : 2*scale*9 < 27*8*3^27 := by decide
theorem logTable :
    logCert 2 1 0 69314718 && logCert 3 1 1 109861228 &&
    logCert 5 1 2 160943791 &&
    logCert 11 1 3 239789527 && logCert 17 1 4 283321334 &&
    logCert 19 1 4 294443897 && logCert 37 1 5 361091791 &&
    logCert 41 1 5 371357206 && logCert 73 1 6 429045944 &&
    logCert 27 2 3 260268968 &&
    logCert 4357 1000 2 147178374 && logCert 17256 10000 0 54557481 &&
    logCert 1852 1000 0 61626613 && logCert 100 1 6 460517018 &&
    logCert 62831852 (10^7) 2 183787704 &&
    logCert 1000000 381966 1 96242367 := by decide +kernel

def shift := lo 1000000 381966 1 / 2000 + 1
def arch12 := (lo 4357 1000 2 / 400000 + 1)*100000
def arch6 := (lo 17256 10000 0 / 20000 + 1)*10000
def massLimit := (lo 27 2 3 / 200000 + 1)*100000

def harmonic := (List.range 100).foldl (fun s j => s + scale / (j+1)) 0
def atanPart (p n parity : Nat) :=
  ((List.range n).filter (fun i => i%2 == parity)).foldl (fun s i =>
    s + scale/((2*i+1)*p^(2*i+1))) 0

theorem machin :
    31415926*10^6 + 16*(atanPart 5 8 1 + 4) + 4*(atanPart 239 5 0 + 3)
    < 16*atanPart 5 8 0 + 4*atanPart 239 5 1 := by decide +kernel
theorem gammaBound :
    (241508000 + up 100 1 6 + 500000)*100000 < harmonic + lo 62831852 (10^7) 2*100000 :=
  by decide +kernel

def feeSaving := (160*lo 5 1 2+88*lo 11 1 3+38*lo 19 1 4+164*241508000
                   - (100*utwo+626*uthree+34*up 17 1 4)) / (368*1000)*1000

theorem fee :
    100*utwo+626*uthree+34*up 17 1 4+368*feeSaving <
    160*lo 5 1 2+88*lo 11 1 3+38*lo 19 1 4+164*241508000 := by decide +kernel
theorem overweight :
    up 27 2 3 < 2*massLimit ∧
    30*10^8 > 5*utwo + 3*uthree + 12*(feeSaving+massLimit) ∧
    26*10^8 > 2*utwo + 3*uthree + 12*(feeSaving+massLimit) := by decide +kernel

theorem selection :
    5*10^12 < (3000000-2*381966)^2 ∧ up 1000000 381966 1 < 2000*shift ∧
    381966*10^6 < (10^6-381966)^2 := by decide +kernel

theorem archSix :
    618^2 < 381966 ∧ 7256^3 > 382*10^9 ∧ up 17256 10000 0 < 2*arch6 ∧
    852^3 > 618034*1000 ∧ 2*utwo+3*up 1852 1000 0 < 12*arch6 := by decide +kernel

theorem leader :
    3*2087*10^6 < 2087^3 ∧ (2087^3-3*2087*10^6)^2 > 8*10^18 ∧
    2087^2 < 4357000 ∧ up 4357 1000 2 < 4*arch12 := by decide +kernel

def cubic (u v z : Nat) : Bool :=
  decide (27*32*v^2*z^3*10^24 < (32*z^3-2*u*10^12)^3)

def rootFloor (u v : Nat) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | n+1, l, h =>
    let m := (l+h)/2
    if cubic u v m then rootFloor u v n l m else rootFloor u v n m h

def rootUp (u v : Nat) := rootFloor u v 15 0 30000 + 1

theorem archTwelve : (List.range 32).all (fun i =>
    let u := 33+i
    let x := rootUp u u
    let y := rootUp u (32-i)
    !cubic u u (x-1) && !cubic u (32-i) (y-1) &&
    cubic u u x && cubic u (32-i) y && decide (x*y < 435700000)) = true :=
  by decide +kernel

/-- Twice the contact and derivative depths, weight in thousandths. -/
def test (c d j w e f g : Nat) : Bool :=
  let charge := if j = 0 then 2*utwo-lthree else 2*utwo+uthree
  logCert (d^2*(2*c-d)^2*1000^4) (384*w^4) e f &&
  decide (8*w ≤ 3000*d ∧ d ≤ c ∧ 1000*(2*c-d) ≤ 8*w ∧
    92000*g + 18*w*charge + 17000*c*10^8 < 36*w*f + 144*w*10^8)

theorem gainRows :
    test 2 2 0 436 0 14239831 31262342 &&
    test 2 2 1 331 1 124449378 14878602 &&
    test 6 4 0 1233 0 14302835 82082528 &&
    test 6 4 1 1000 1 98082925 35414709 &&
    test 10 8 0 2135 0 14418724 149420226 &&
    test 10 8 1 1622 1 124341400 69156625 &&
    test 12 10 0 2578 0 14458667 181849129 &&
    test 12 10 1 1959 1 124290573 84921635 &&
    test 14 12 0 3020 0 14332086 213938527 &&
    test 14 12 1 2294 1 124316011 100428661 &&
    test 16 14 0 3460 0 14314126 245818291 &&
    test 16 14 1 2628 1 124332321 115776409 &&
    test 7 5 0 1462 0 14346098 99465213 &&
    test 9 7 1 1453 1 124244675 61121364 &&
    test 4 2 1 750 0 16989903 12001123 := by decide +kernel

theorem edgeLogs :
    logCert 4 3 0 28768207 && logCert 9 8 0 11778303 &&
    logCert 3 2 0 40546510 := by decide +kernel

theorem edgeGains :
    test 4 2 0 750 0 16989903 44200000 ∧
    92*45500000 + 36*up 9 8 0 + 18*(2*utwo-lthree)
      < 36*lo 4 3 0 + 5*10^8 + 36*10^8 ∧
    184*19000000 + 18*(2*utwo+uthree)
      < 36*(lo 4 3 0+lo 9 8 0)+72*lo 3 2 0+36*10^8 := by decide +kernel
end RealKFull
