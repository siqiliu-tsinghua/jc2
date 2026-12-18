module

public import J2.Seven360.Cubic.Proper
public import J2.Seven345.Rows

/-! # Interpolation in the absence of a horizontal bound -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


open SevenPair TwoTwentyEight Moment

variable {D₀ E₀ A₀ B₀ : Plane K}

theorem OpenRows.affine (c : OpenRows P Q A₀ B₀) (h : Twins P Q f J n)
    (hn : n ≤ 18) (hlow : Low P Q n 3) :
    ∃ F L : Polynomial K, F.natDegree ≤ 1 ∧ coeffX A₀ 4 = span K^3*F + span K^6*L := by
  obtain ⟨L,hl⟩ := c.proper (j := 0) h hn (hlow _ (by decide))
  rw [pow_zero,one_mul] at hl
  have hd := lower_degree hl (fun _ hj => c.proper h hn (hlow _ hj))
  obtain ⟨F,hF⟩ := both_dvd (k := 26) (fun _ _ e => (c.local_bounds h e).1)
    (i := 4) (l := 3) (by decide)
  have he : coeffX A₀ 4-span K^6*L = span K^3*(F-span K^3*L) := by rw [hF]; ring
  rw [he] at hd
  exact ⟨_,_,numerator (k := 1) hd,sub_eq_iff_eq_add.mp he⟩

theorem OpenRows.interpolate (c : OpenRows P Q A₀ B₀)
    (h : Twins P Q f J n)
    (hn : n ≤ 18) (hlow : Low P Q n 3) :
    entry (atPoint 0 (-1) A₀) 4 4 =
      2*entry (atPoint 0 (-1) A₀) 4 3-entry (atPoint 1 1 A₀) 4 3 ∧
    entry (atPoint 1 1 A₀) 4 4 =
      entry (atPoint 0 (-1) A₀) 4 3-2*entry (atPoint 1 1 A₀) 4 3 := by
  obtain ⟨F,L,hd,he⟩ := c.affine h hn hlow
  have hv : coeffX A₀ 4 = span K^3*(F+span K^3*L) := by rw [he]; ring
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  have h₀ := (c.local_bounds h e₀).1
  have h₁ := (c.local_bounds h e₁).1
  rw [at_first (k := 26) (j := 2) h₀ (-1) (i := 4) (by decide),
    at_first (k := 26) (j := 2) h₁ 1 (i := 4) (by decide),
    at_entry 4 3,at_entry 4 3,e₀.next hv,e₁.next hv,e₀.value hv,e₁.value hv,low_terms hd]
  norm_num [span,Polynomial.derivative_mul,Polynomial.derivative_pow]
  constructor <;> ring

theorem OpenRows.opposite (s : OpenRows P Q A₀ B₀) (h : Twins P Q f J n)
    (hn : n ≤ 18) (hlow : Low P Q n 4) :
    entry (atPoint 0 (-1) A₀) 4 3 = -entry (atPoint 1 1 A₀) 4 3 := by
  obtain ⟨L,hl⟩ := s.proper h hn (hlow 0 (by decide))
  rw [pow_zero,one_mul] at hl
  have h₃ := SevenPair.lower_degree hl
    (fun j hj => s.proper h hn (hlow j (by omega)))
  have hl' : (coeffX A₀ 4-span K^6*L).natDegree ≤ 6 := by
    by_cases he : coeffX A₀ 4-span K^6*L = 0
    · simp [he]
    obtain ⟨V,hv⟩ := s.proper h hn (hlow 4 le_rfl)
    let f := coeffX A₀ 4-span K^6*L
    have hd : (X^4*f).natDegree = 4+f.natDegree := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) he,natDegree_X_pow]
    have heq : X^4*f = X^4*coeffX A₀ 4-span K^6*V := by
      apply sub_eq_zero.mp
      apply eq_zero_of_dvd_of_natDegree_lt (show span K^6 ∣ _ from
        ⟨V-X^4*L,by unfold f; ring⟩)
      rw [natDegree_pow,span_degree]
      exact lt_of_le_of_lt (natDegree_sub_le _ _) (by change f.natDegree ≤ 7 at h₃; omega)
    rw [← heq,hd] at hv
    change f.natDegree ≤ 6
    omega
  have ha (z ε : K) (e : EndPoint z ε) := (s.local_bounds h e).1
  obtain ⟨u,hu⟩ := Seven345.constant_factor (dvd_sub (both_dvd (k := 26) ha (by decide))
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 3 ≤ 6)) _)) hl'
  have hx : coeffX A₀ 4 = span K^3*(C u+span K^3*L) := by linear_combination hu
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  rw [at_first (k := 26) (j := 2) (ha _ _ e₀) (-1) (i := 4) (by decide),
    at_first (k := 26) (j := 2) (ha _ _ e₁) 1 (i := 4) (by decide),
    e₀.value hx,e₁.value hx]
  norm_num [span]

end Cubic

end J2.Seven360
