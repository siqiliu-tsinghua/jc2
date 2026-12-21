module

public import J2.TwentyFour396.Homogeneous
public import J2.Good.Polynomial

/-! # Reduction of the three units and the homogeneous equations -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Good IsLocalRing

universe w
variable {K : Type w} [Field K] {O : ValuationSubring K} {s : Units3 K}

def units43 (K : Type*) [Field K] : Units3 K := ⟨14,23,38,31⟩

theorem nz43 [CharP K 43] (n : ℕ) [n.AtLeastTwo] (h : ¬ 43 ∣ n) :
    (OfNat.ofNat n:K) ≠ 0 := by
  rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff K 43]
  exact h

variable [CharP (ResidueField O) 43]

omit [CharP (ResidueField O) 43] in
private theorem redDiv {x y : K} {a b : ResidueField O}
    (hx : Red O x a) (hy : Red O y b) (hb : b ≠ 0) : Red O (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact hx.mul (hy.inv hb)

structure Reduced (O : ValuationSubring K) (s : Units3 K) : Prop where
  b : Red O s.b 14
  u : Red O s.u 23
  v : Red O s.v 38
  w : Red O s.w 31

local macro "redUnits" : tactic =>
  `(tactic| (repeat' first
      | assumption
      | apply Red.add
      | apply Red.sub
      | apply Red.mul
      | apply Red.pow
      | apply Red.neg
      | apply Red.zero
      | apply Red.one
      | apply Red.ofNat
      | refine redDiv ?_ ?_ (nz43 _ (by decide))))

open Units3 in
theorem Units3.Normal.reduce [CharZero K] (r : s.Normal) (hb : Red O s.b 14) :
    Reduced O s := by
  have hp : (43:ResidueField O) = 0 := by exact_mod_cast CharP.cast_eq_zero _ 43
  have hu : Red O s.u 23 := by
    apply ((Red.ofNat O 2).sub ((Red.ofNat O 13).mul ((Red.one O).add hb))).solve
      (Red.ofNat O 29) (nz43 29 (by decide))
    · have h := r.first
      unfold t1 e1 l1 m1 at h
      linear_combination 2*h
    · linear_combination 20*hp
  have hv : Red O s.v 38 := by
    have he : Red O (6*(1+s.b^2)-(7*(1+s.b)+16*s.u)^2+(1+s.b+3*s.u)*(7*(1+s.b)+16*s.u))
        (6*(1+14^2)-(7*(1+14)+16*23)^2+(1+14+3*23)*(7*(1+14)+16*23)) := by redUnits
    apply he.solve (Red.ofNat O 13) (nz43 13 (by decide))
    · have h := r.second
      simp only [t2,e2,e1,l1,l2,m1,m2] at h
      linear_combination 2*h
    · linear_combination 4263*hp
  refine ⟨hb,hu,hv,?_⟩
  let E (L : Type w) [Field L] (b u v : L) :=
    let r := 7*(1+b)+16*u
    let t := -7*(1+b^2)+16*v
    0-(22*(1+b^3)+6*r*t+2*r^3-3*(1+b+3*u)*(t+r^2)+6*(1+b^2-3*v)*r)
  have he : Red O (E K s.b s.u s.v) (E (ResidueField O) 14 23 38) := by
    dsimp [E]; redUnits
  apply he.solve (Red.ofNat O 46) (nz43 46 (by decide))
  · have h := r.third
    simp only [t3,e3,e2,e1,l1,l2,l3,m1,m2,m3] at h
    dsimp [E]
    linear_combination 12*h
  · dsimp [E]
    linear_combination 3571430*hp

variable {i j z u : K} {i' j' z' u' : ResidueField O}
    {x : Fin 6 → K} {x' : Fin 6 → ResidueField O}
    {y : ℕ → K} {y' : ℕ → ResidueField O}

namespace Reduced

omit [CharP (ResidueField O) 43] in
theorem e1 (r : Reduced O s) (hi : Red O i i') :
    Red O (s.e1 1 i) ((units43 _).e1 1 i') := by
  obtain ⟨hb,hu,_,_⟩ := r
  simp only [Units3.e1,Units3.l1,units43]
  redUnits

theorem e2 (r : Reduced O s) (hi : Red O i i') :
    Red O (s.e2 1 i) ((units43 _).e2 1 i') := by
  obtain ⟨hb,hu,hv,_⟩ := r
  simp only [Units3.e2,Units3.l1,Units3.l2,units43]
  redUnits

theorem e3 (r : Reduced O s) (hi : Red O i i') :
    Red O (s.e3 1 i) ((units43 _).e3 1 i') := by
  obtain ⟨hb,hu,hv,hw⟩ := r
  simp only [Units3.e3,Units3.l1,Units3.l2,Units3.l3,units43]
  redUnits

theorem mix (r : Reduced O s) (hi : Red O i i') :
    Red O (s.mix 1 i) ((units43 _).mix 1 i') := by
  obtain ⟨hb,hu,_,_⟩ := r
  simp only [Units3.mix,Units3.e1,Units3.l1,Units3.m1,units43]
  redUnits

theorem line_red (r : Reduced O s) (hi : Red O i i') (hj : Red O j j') (hz : Red O z z')
    (hu : Red O u u') (hx : ∀ k, Red O (x k) (x' k)) :
    Red O (line s i j z u x) (line (units43 _) i' j' z' u' x') := by
  have := r.mix hi
  have := r.e3 hi
  have := hx 0
  have := hx 1
  have := hx 2
  have := hx 3
  have := hx 5
  unfold line
  redUnits

theorem edge_red (r : Reduced O s) (hi : Red O i i') (hj : Red O j j') (hz : Red O z z')
    (hu : Red O u u') (hx : ∀ k, Red O (x k) (x' k)) :
    Red O (edge s i j z u x) (edge (units43 _) i' j' z' u' x') := by
  have := r.e1 hi
  have := r.e2 hi
  have := hx 4
  have := hx 5
  unfold edge
  redUnits

end Reduced

set_option maxHeartbeats 2000000 in
theorem Live.reduce (e : Live s y z u x) (r : Reduced O s)
    (hy : ∀ k, k < 6 → Red O (y k) (y' k)) (hz : Red O z z') (hu : Red O u u')
    (hx : ∀ k, Red O (x k) (x' k)) :
    Live (units43 _) y' z' u' x' := by
  have h₁ := hy 1 (by decide)
  have h₂ := hy 2 (by decide)
  have h₃ := hy 3 (by decide)
  have h₄ := hy 4 (by decide)
  have h₅ := hy 5 (by decide)
  have := r.b
  have := r.e1 (Red.one O)
  have := r.e2 (Red.one O)
  have := r.e1 (Red.ofNat O 2)
  have := r.e2 (Red.ofNat O 2)
  have := hx 0
  have := hx 2
  have := hx 3
  have := hx 4
  have := hx 5
  have := r.line_red (Red.one O) h₁ (Red.one O) hu hx
  have := r.line_red (Red.ofNat O 2) h₂ h₁ hu hx
  have := r.line_red (Red.ofNat O 3) h₃ h₂ hu hx
  have := r.line_red (Red.ofNat O 4) h₄ h₃ hu hx
  have := r.line_red (Red.ofNat O 5) h₅ h₄ hu hx
  have := r.edge_red (Red.one O) h₁ hz hu hx
  have := r.edge_red (Red.ofNat O 2) h₂ hz hu hx
  have := r.edge_red (Red.ofNat O 4) h₄ hz hu hx
  refine ⟨Red.eq ?_ ?_ e.center,Red.of_eq_zero ?_ e.zero,Red.of_eq_zero ?_ e.one,
    Red.of_eq_zero ?_ e.two,Red.of_eq_zero ?_ e.three,Red.of_eq_zero ?_ e.four,
    Red.of_eq_zero ?_ e.five⟩ <;> redUnits

end J2.TwentyFour396
