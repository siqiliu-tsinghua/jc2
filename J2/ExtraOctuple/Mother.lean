module

public import J2.ExtraOctuple.Cancel
public import J2.TripleClock.Labels

/-! # The cubic heavy and light factors and the residual clock -/

@[expose] public section
noncomputable section
namespace J2.ExtraOctuple
open Polynomial Residue Poles Minors Octuple RationalMinors

variable {K : Type*} [Field K] {P Q H U V R B : Plane K} {f g A : K[X]} {J z w u : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
open TripleClock

def three (z w u : K) := (X-C z)*(X-C w)*(X-C u)

theorem monic (z w u : K) : (three z w u).Monic :=
  ((monic_X_sub_C z).mul (monic_X_sub_C w)).mul (monic_X_sub_C u)

theorem deg (z w u : K) : (three z w u).natDegree = 3 := by
  rw [three,((monic_X_sub_C z).mul (monic_X_sub_C w)).natDegree_mul (monic_X_sub_C u),
    (monic_X_sub_C z).natDegree_mul (monic_X_sub_C w),natDegree_X_sub_C,natDegree_X_sub_C,
    natDegree_X_sub_C]

theorem count (x z w u : K) [DecidableEq K] :
    (three z w u).rootMultiplicity x =
      (if x = z then 1 else 0)+(if x = w then 1 else 0)+(if x = u then 1 else 0) := by
  have hl (c : K) : (X-C c).rootMultiplicity x = if x = c then 1 else 0 := by
    split
    next h => exact simple_order (by simp [h]) (by simp)
    next h => exact rootMultiplicity_eq_zero (by simpa [IsRoot,sub_ne_zero] using h)
  rw [three,rootMultiplicity_mul (monic z w u).ne_zero,
    rootMultiplicity_mul ((monic_X_sub_C z).mul (monic_X_sub_C w)).ne_zero,hl,hl,hl]

variable [CharZero K] [IsAlgClosed K]

theorem Input.factors (t : Input P Q f J) (s : Trio f z w u) :
    ∃ L R : K[X], f = three z w u ^ 8*L ∧ L.Monic ∧ L.natDegree = 3 ∧
      (∀ x ∈ [z,w,u], L.eval x ≠ 0) ∧ R.natDegree = 12 ∧
      Eightfold.Mother.clockOp (three z w u) L R = 1 := by
  classical
  have hd := s.distinct
  simp at hd
  have ht (x) (hx : x ∈ [z,w,u]) : (three z w u).rootMultiplicity x = 1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [count,hd,Ne.symm hd.2.1.1,Ne.symm hd.2.1.2,Ne.symm hd.2.2]
  have hm := (monic z w u).pow 8
  have hdiv : three z w u ^ 8 ∣ f := by
    apply GD.dvd_of_orders hm.ne_zero
    intro x
    rw [order_pow (monic z w u).ne_zero]
    by_cases hx : x ∈ [z,w,u]
    · rw [ht x hx,s.high x hx]
    simp at hx
    simp [count,hx]
  obtain ⟨L,hL⟩ := hdiv
  have hmn := t.face.monic
  have hdeg := t.face.degree
  rw [hL] at hmn hdeg
  have hl := hm.of_mul_monic_left hmn
  rw [hm.natDegree_mul hl,natDegree_pow,deg] at hdeg
  have he (x) : f.rootMultiplicity x =
      8*(three z w u).rootMultiplicity x+L.rootMultiplicity x := by
    rw [hL,rootMultiplicity_mul hmn.ne_zero,order_pow (monic z w u).ne_zero]
  have h₁ (x) (hx : x ∈ [z,w,u]) : L.rootMultiplicity x = 0 := by
    have hu := he x
    rw [s.high x hx,ht x hx] at hu
    omega
  obtain ⟨S,hs⟩ := t.face.clock
  rw [hL] at hs
  obtain ⟨R,hR,hr⟩ := residual hs (monic z w u) (deg z w u) hl (by omega) (by
    intro x
    rw [← hL]
    by_cases hx : x ∈ [z,w,u]
    · exact (s.high x hx).le
    exact (s.low x hx).trans (by decide)) (by
    intro x
    by_cases hx : x ∈ [z,w,u]
    · rw [h₁ x hx]; decide
    have := s.low x hx
    rw [he] at this
    omega)
  exact ⟨L,R,hL,hl,by omega,fun x hx h => (h₁ x hx).not_gt
    ((rootMultiplicity_pos hl.ne_zero).mpr h),hR,hr⟩

theorem Input.amplitude {L : K[X]} (t : Input P Q f J) (hz : f.rootMultiplicity z = 8)
    (hf : f = three z w u ^ 8*L) (hw : z ≠ w) (hu : z ≠ u) (hl : L.eval z ≠ 0) :
    ∃ a k, a ≠ 0 ∧ Signal (left P) (right Q) z a ∧ label k ∧
      256*(3*J)^3 = 13^3*k*(((z-w)*(z-u))^8*L.eval z)^2*a^13 := by
  let F := ((X-C w)*(X-C u))^8*L
  have hh : f = (X-C z)^8*F := by
    rw [hf,three,mul_assoc (X-C z),mul_pow,mul_assoc]
  have he : F.eval z = ((z-w)*(z-u))^8*L.eval z := by simp [F]
  obtain ⟨a,ha,hs,k,hk,hv⟩ := signal_law t.face hz hh
    (by
      rw [he]
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (sub_ne_zero.mpr hw) (sub_ne_zero.mpr hu))) hl)
  exact ⟨a,k,ha,hs,hk,he ▸ hv⟩

theorem Input.model (t : Input P Q f J) (s : Trio f z w u) :
    ∃ (z w k l : K) (L R V : K[X]), z ≠ 0 ∧ Model z w k l L R V := by
  obtain ⟨L,R,hf,hl,dl,hv,dr,he⟩ := t.factors s
  have hn := s.distinct
  simp at hn
  have h₁ : z ≠ w := hn.2.1.1
  have h₂ : z ≠ u := hn.2.1.2
  have h₃ : w ≠ u := hn.2.2
  obtain ⟨a,k,ha,sa,hk,ek⟩ := t.amplitude (s.high z (by simp)) hf h₁ h₂ (hv _ (by simp))
  have hf' : f = three w u z ^ 8*L := by
    rw [hf,three,three]
    congr 2
    ring
  have hf'' : f = three u z w ^ 8*L := by
    rw [hf,three,three]
    congr 2
    ring
  obtain ⟨b,l,hb,sb,hl',el⟩ := t.amplitude (s.high w (by simp)) hf' h₃ h₁.symm (hv _ (by simp))
  obtain ⟨c,j,_,sc,hj,ej⟩ := t.amplitude (s.high u (by simp)) hf'' h₂.symm h₃.symm (hv _ (by simp))
  obtain ⟨h,h'⟩ := t.cancel s sa sb sc
  have hp := linked h₁ h₂ ha h h' ek el
  have ht := linked h₃ h₁.symm hb (q := c) (r := a) (by linear_combination h)
    (by linear_combination h') el ej
  exact assemble he hl dl dr h₁ h₃ h₂.symm hk hl' hj hp ht

end J2.ExtraOctuple
