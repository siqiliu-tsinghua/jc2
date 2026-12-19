module

public import J2.ThreeEightyFour.TwelveTrio

/-! # Two quadratic equations and one determinantal constraint -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve.Trio
open Polynomial

variable {K : Type*} [Field K] {A L M B R T : K[X]} {a b c d u v w x y z : K}

section
variable {S : Type*} [Add S] [Sub S] [Mul S] [OfNat S 0] [OfNat S 1] [OfNat S 2]
    [OfNat S 3] [OfNat S 6]

def delta (v : S) : Trio S := ⟨v,0,1⟩
def first (a b : S) : Trio S := ⟨b,2*a,3⟩
def second (a : S) : Trio S := ⟨2*a,6,0⟩
def slope (p : Trio S) : Trio S := ⟨p.mid,2*p.hi,0⟩
def indet : Trio S := ⟨0,1,0⟩

/-- Remainder of the negative of the square expression, modulo the second cubic. -/
def squareRow (a b d v : S) (p : Trio S) : Trio S :=
  let m := prod (a+1) b (d+v)
  let e := delta v
  let t := m e e
  let s := m (m t t) e
  m (m p p) (m s (first (a+1) b))

def factor (a b d v : S) := prod a b d (first a b) (delta v)

def factorD (a b d v : S) :=
  (prod a b d (second a) (delta v)).plus (prod a b d (first a b) (first (a+1) b))

def leftPart (a b d v : S) (p : Trio S) :=
  (prod a b d (factorD a b d v) p).minus (prod a b d (factor a b d v) p.slope)

def rightPart (a b d v : S) (p : Trio S) := prod a b d (factor a b d v) p

def colOne (a b d : S) (p q : Trio S) := (prod a b d p indet).plus q

def colTwo (a b d : S) (p q : Trio S) :=
  (prod a b d p (delta 0)).plus ((prod a b d q indet).scale 2)

def directionRow (a b d v : S) (p : Trio S) : S :=
  let l := leftPart a b d v p
  let r := rightPart a b d v p
  det l (colOne a b d l r) (colTwo a b d l r)

end

variable {p q t : Trio K}

theorem poly_delta (a b d v : K) :
    cubic (a+1) b (d+v)-cubic a b d = (delta v).poly := by
  simp [delta,poly,cubic]
  ring

theorem poly_first (a b d : K) : derivative (cubic a b d) = (first a b).poly := by
  norm_num [cubic,poly,first,derivative_pow,derivative_mul,map_ofNat]
  ring

theorem poly_second (a b d : K) :
    derivative (derivative (cubic a b d)) = (second a).poly := by
  rw [poly_first]
  norm_num [poly,first,second,derivative_pow,derivative_mul,map_ofNat]
  ring

theorem poly_slope (p : Trio K) : derivative p.poly = p.slope.poly := by
  norm_num [poly,slope,derivative_pow,derivative_mul,map_ofNat]
  ring

theorem square_zero (hs : cubic (a+1) b (d+v) ∣
    p.poly^2*cubic a b d^5*derivative (cubic (a+1) b (d+v))-C w) :
    (squareRow a b d v p).mid = 0 ∧ (squareRow a b d v p).hi = 0 := by
  have he : Red (a+1) b (d+v) (-cubic a b d) (delta v) := by
    rw [Red,← poly_delta a b d v]
    convert dvd_neg.mpr (dvd_refl (cubic (a+1) b (d+v))) using 1
    ring
  have ht := he.mul he
  have hl := exact_red (a+1) b (d+v) (poly_first (a+1) b (d+v))
  have hp := exact_red (a+1) b (d+v) (rfl : p.poly = p.poly)
  have hc := exact_red (a+1) b (d+v)
    (show C w = (⟨w,0,0⟩ : Trio K).poly by simp [poly])
  have hm := ((hp.mul hp).mul (((ht.mul ht).mul he).mul hl)).plus hc
  simpa only [squareRow,plus,add_zero] using (hm.zero (by convert dvd_neg.mpr hs using 1; ring)).2

theorem det_zero {F G : K[X]} (hf : Red a b d F p) (hg : Red a b d G q)
    (ht : t.Active) (h : cubic a b d ∣ F*t.poly+G*derivative t.poly) :
    det p (colOne a b d p q) (colTwo a b d p q) = 0 := by
  have hx := exact_red a b d (show X = (indet : Trio K).poly by simp [poly,indet])
  have hy := exact_red a b d (show X^2 = (delta (0:K)).poly by simp [poly,delta])
  have hu := (hf.mul hx).plus hg
  have hv := (hf.mul hy).plus ((hg.mul hx).scale 2)
  have hr := ((hf.scale t.lo).plus (hu.scale t.mid)).plus (hv.scale t.hi)
  apply action_det ht
  apply hr.zero
  convert h using 1
  rw [poly_slope]
  simp [poly,slope,map_ofNat]
  ring

theorem direction_zero (ht : t.Active)
    (hm : cubic a b d ∣ minor (cubic a b d) (cubic (a+1) b (d+v)) p.poly t.poly) :
    directionRow a b d v p = 0 := by
  have hl : Red a b d (cubic (a+1) b (d+v)) (delta v) := by
    rw [Red,← poly_delta a b d v,sub_sub_cancel]
  have ha := exact_red a b d (poly_first a b d)
  have hf := ha.mul hl
  have hg := ((exact_red a b d (poly_second a b d)).mul hl).plus
    (ha.mul (exact_red a b d (poly_first (a+1) b (d+v))))
  have hp := exact_red a b d (rfl : p.poly = p.poly)
  apply det_zero ((hg.mul hp).minus (hf.mul (exact_red a b d (poly_slope p)))) (hf.mul hp) ht
  convert dvd_neg.mpr hm using 1
  rw [minor,derivative_mul]
  ring

theorem obstruction (h : System31 (cubic a b d) (cubic (a+1) b (d+v))) :
    ∃ p : Trio K, p.Active ∧ (squareRow a b d v p).mid = 0 ∧
      (squareRow a b d v p).hi = 0 ∧ directionRow a b d v p = 0 := by
  obtain ⟨B,R,w,g⟩ := h.relation
  obtain ⟨p,rfl,hp⟩ := obtain_trio g.bd g.bn
  obtain ⟨t,rfl,ht⟩ := obtain_trio g.rd g.rn
  obtain ⟨h₁,h₂⟩ := square_zero g.square
  exact ⟨p,hp,h₁,h₂,direction_zero ht g.minor⟩

end J2.ThreeEightyFour.Twelve.Trio
