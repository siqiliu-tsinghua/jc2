module

public import J2.CubicPrime.Leading
public import J2.CubicPrime.Lift
public import J2.Minors.Reflect
public import J2.Residue.FirstWidth
public import J2.MomentOrder.Group
public import J2.Poles.Translate
public import J2.PowerTrace.Budget
import J2.Poles.Angle

/-! # From the two exact amplitudes to a nonzero third minor -/

@[expose] public section
noncomputable section
namespace J2.CubicPrime
open Polynomial Residue Poles Minors Hankel

variable {K : Type*} [Field K] {P Q R U V H G T : Plane K} {f g : K[X]}
    {z w x₀ J v : K} {a i j k l N D c B p γ : ℕ} {M : ℕ → K[X]}

open scoped Classical

variable [CharZero K] [IsAlgClosed K]

def Case (D c B k l a p : ℕ) :=
  (D = 14 ∧ c = 6 ∧ B = 14 ∧ k = 10 ∧ l = 2 ∧ a = 4 ∧ p = 23) ∨
  (D = 11 ∧ c = 3 ∧ B = 22 ∧ k = 16 ∧ l = 3 ∧ a = 2 ∧ p = 37)

local macro "cases_bounds " e:ident : tactic => `(tactic|
  (rcases $e:ident with ⟨d,e,f,g,h,i,j⟩|⟨d,e,f,g,h,i,j⟩ <;>
    simp only [d,e,f,g,h,i,j] at * <;> omega))

theorem selected (hcase : Case D c B k l a p)
    (h : Face 3 4 D c B P Q f J) (h0 : f.rootMultiplicity 0 = k)
    (hl : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ l)
    (hr : Read P (y K^j*Q) P (3*B) 256 g)
    (hj : j ≤ 4) (hi : 3*i ≤ a*(k+1+j)) :
    Value P (y K^j*Q) (3*k) 256 i (g.coeff i) := by
  obtain ⟨T,ht,rfl⟩ := hr
  rw [slice_coeff]
  have hh := ht.select_local (z := 0) (i := i) (k := 3*k)
    (by rw [h.first,order_pow h.monic.ne_zero,h0])
    (by cases_bounds hcase) (by cases_bounds hcase) (by cases_bounds hcase)
  suffices Value (center 0 P) (center 0 (y K^j*Q)) (3*k) 256 i
      (entry T i (3*B-1)) by simpa [center] using this
  apply hh
  intro z m v hz hm he hv
  rw [h.first,order_pow h.monic.ne_zero] at he
  have := hl z hz
  rw [map_mul] at hv
  exact MomentOrder.light (h.source.centered z).single (l := 3*l) (by cases_bounds hcase)
    (by cases_bounds hcase) (by cases_bounds hcase) hm (by omega) hv

omit [CharZero K] [IsAlgClosed K] in
theorem local_term (hcase : Case D c B k l a p) (hb : Both K k p)
    (t : Tie U V 3 4 k a 3)
    (hr : GD.Terminal 3 4 k 3 p (initialCol U a 3 (3*k)) (initialCol V a 3 (4*k)) f g w J)
    (hj : j ≤ 4) (hi : 3*i ≤ a*(k+1+j)) (hv : Value U (y K^j*V) (3*k) 256 i v) :
    v ≠ 0 ↔ 3*i = a*(k+1+j) := by
  obtain ⟨hy,he⟩ := MomentOrder.y_lead K a 3 j
  obtain ⟨hq,hd⟩ := hy.initial_mul t.second
  have hk : 0 < 3*k := by cases_bounds hcase
  refine ⟨fun hn => hi.eq_or_lt.resolve_right fun hlt => hn ?_,fun heq => ?_⟩
  · exact hv.early hk t.ap t.bp t.first hq (by cases_bounds hcase) (by cases_bounds hcase)
  obtain ⟨T,hT,hv',hd'⟩ := hv.leading hk t.ap t.bp t.first hq
    (by cases_bounds hcase) (by cases_bounds hcase) hr.da
  rw [hd,he] at hd'
  refine hb hr (by cases_bounds hcase : j = 1 ∨ j = 4) ⟨T,?_,?_,hd'⟩
  · rw [hr.da]
    by_cases hz : T = 0
    · simp [hz,hr.kp]
    exact (natDegree_lt_iff_degree_lt hz).mpr hT
  rw [leadingCoeff,hr.da]
  exact hv'

theorem minor (hcase : Case D c B k l a p) (hb : Both K k p)
    (h : Face 3 4 D c B P Q f J) (h0 : f.rootMultiplicity 0 = k)
    (hl : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ l)
    (ht : Minors.Table P Q P (3*B) 256 2 M)
    (path : Shifts 3 4 c k P Q U V) (hc : Chart U V 3 4 D c k) (t : Tie U V 3 4 k a 3) :
    (principal M 3).det.coeff (a*(k+3)) ≠ 0 := by
  obtain ⟨h',L,hL,he⟩ := move h ht (by cases_bounds hcase) path
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero 0
  rw [h0] at hF
  have hh := t.endForm hc (z := 0) (by simpa [center] using path) h.first h.second (h.centered 0)
    hF (d := 3*D-a*k) (by cases_bounds hcase) (by cases_bounds hcase) (by cases_bounds hcase)
  obtain ⟨A,G,hr⟩ := hh.compress (q := p)
    (div_ne_zero (mul_ne_zero (by norm_num) h.jn)
      (Nat.cast_ne_zero.mpr (by cases_bounds hcase)))
    (by decide) (by cases_bounds hcase) (by decide) (by cases_bounds hcase)
  rw [← he]
  refine third (a := a) (k := k) ?_ (by
    rcases hcase with ⟨_,_,_,hk,_,ha,_⟩|⟨_,_,_,hk,_,ha,_⟩
    · exact .inl ⟨hk,ha⟩
    exact .inr ⟨hk,ha⟩)
  intro j hj i hi
  exact local_term hcase hb t hr hj hi (selected hcase h' h0 hl (hL j hj) hj hi)

end J2.CubicPrime
