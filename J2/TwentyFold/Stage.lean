module

public import J2.TwentyFold.Tangent
public import J2.Cover.Original
public import J2.Residue.Reverse

/-! # The two degree bounds and the change to T = t y³ -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open MvPolynomial Residue Poles

variable {K : Type*} [Field K] {P Q U V W : Plane K} {A B H R T : Polynomial K}
    {a b c d e j u v z w : K} {i k l m n r : ℕ}

/-- The first change to t = 1/s and the independent variable y. -/
def turn (r : ℕ) (P : Plane K) :=
  subst (y K) (x K) (reindex (dir 1 1) (↑(27*r:ℕ)) 1 P)

/-- The next variable is T = t y³. -/
def stage (r : ℕ) (P : Plane K) := reindex (mixed 3 1) (r:ℤ) 1 (turn r P)

structure Band (r : ℕ) (P : Plane K) : Prop where
  high : Bound (dir 1 1) P (↑(27*r:ℕ))
  low : Bound (inward 4 3) P (-(↑(80*r:ℕ):ℤ))
  tip : entry P 0 (20*r) ≠ 0

theorem Band.hit (h : Band r P) {m : Exponent} (hm : m ∈ (turn r P).support) :
    ∃ p ∈ P.support, m 0 = p 1 ∧ m 1+p 0+p 1 = 27*r := by
  have hs := (Cover.swap_mem _ _ _).mp (show idx (m 0) (m 1) ∈ (turn r P).support by
    rwa [idx_eta])
  obtain ⟨p,hp,he⟩ := reindex_hit hs
  obtain ⟨h₁,h₂⟩ := idx_eq_iff.mp he
  have ht := h.high _ hp
  rw [wt_dir] at ht h₁
  exact ⟨p,hp,h₂,by omega⟩

theorem Band.bound (h : Band r P) : Bound (mixed 3 1) (turn r P) r := by
  intro m hm
  obtain ⟨p,hp,h₀,h₁⟩ := h.hit hm
  have hl := h.low p hp
  rw [wt_inward] at hl
  rw [wt_mixed]
  omega

theorem Band.support (h : Band r P) {m : Exponent} (hm : m ∈ (stage r P).support) :
    m 1 ≤ 7*r ∧ (m 1 = 7*r → m 0 = 0) ∧ (m 1 = 0 → r ≤ m 0) := by
  obtain ⟨p,hp,rfl⟩ := reindex_hit hm
  obtain ⟨v,hv,h₀,h₁⟩ := h.hit hp
  have hl := h.low v hv
  rw [wt_inward] at hl
  rw [idx_left,idx_right,wt_mixed]
  omega

theorem Band.tip' (h : Band r P) : entry (stage r P) 0 (7*r) ≠ 0 := by
  have hn : entry (turn r P) (20*r) (7*r) ≠ 0 := by
    rw [turn,entry,← mem_support_iff, Cover.swap_mem,mem_support_iff,← entry,
      h.high.reindex_entry (i := 0) (by omega)]
    exact h.tip
  have he := Cover.mixed_entry h.bound (by decide : 0 < 1)
    (mem_support_iff.mpr (show (turn r P).coeff (idx (20*r) (7*r)) ≠ 0 from hn))
  have hd : ((r:ℤ)-wt (mixed ↑(3:ℕ) ↑(1:ℕ)) (idx (20*r) (7*r))).toNat = 0 := by
    rw [wt_mixed,idx_left,idx_right]; omega
  rw [hd,idx_right] at he
  exact he.trans_ne hn

theorem Band.rim (h : Band r P) :
    Bound (axis 1) (stage r P) (↑(7*r:ℕ)) ∧
      ∃ v : K, v ≠ 0 ∧ slice (stage r P) (7*r) = Polynomial.C v := by
  constructor
  · intro m hm
    rw [wt_axis]
    exact_mod_cast (h.support hm).1
  refine ⟨_,h.tip',?_⟩
  ext n
  rw [slice_coeff,Polynomial.coeff_C]
  split
  next he => rw [he]
  next he =>
    by_contra hn
    have ht := h.support (mem_support_iff.mpr hn)
    rw [idx_left,idx_right] at ht
    exact he (ht.2.1 rfl)

theorem Band.origin (h : Band r P) :
    ∀ i < r, entry (stage r P) i 0 = 0 := by
  intro i hi
  by_contra hn
  have ht := h.support (mem_support_iff.mpr hn)
  rw [idx_left,idx_right] at ht
  exact hi.not_ge (ht.2.2 rfl)

def offset (c u a : K) : Polynomial K :=
  Polynomial.C c*Polynomial.X^4 + Polynomial.C (c*u)*Polynomial.X^3 +
    Polynomial.C a*Polynomial.X^2-Polynomial.C (a*u)*Polynomial.X

def translate (R : Polynomial K) (P : Plane K) := subst (x K) (y K+along R) P

def output (r : ℕ) (R : Polynomial K) (P : Plane K) :=
  reindex (dir 1 0) (r:ℤ) 1 (translate R (stage r P))

theorem Band.translated (h : Band r P) (R : Polynomial K) :
    Bound (axis 1) (translate R (stage r P)) (↑(7*r:ℕ)) ∧
      ∃ v : K, v ≠ 0 ∧ slice (translate R (stage r P)) (7*r) = Polynomial.C v := by
  obtain ⟨hb,v,hv,he⟩ := h.rim
  refine ⟨hb.subst (bound_x K _) ((bound_y K _).add ((along_bound R).mono (by decide))),
    v,hv,?_⟩
  simpa [translate,moveY,sub_eq_add_neg,he] using hb.slice_moveY (-R)

end J2.TwentyFold
