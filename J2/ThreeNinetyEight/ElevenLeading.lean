module

public import J2.ThreeNinetyEight.ElevenInput
public import J2.Minors.Moving
public import J2.Minors.Anti
public import J2.GD.Jet.Theta

/-! # Initial moment bounds and monic moving weights -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ExtraEleven
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V W G : Plane K} {f A Y Z : K[X]} {J z t w a b θ Λ μ ν : K}
    {M : ℕ → K[X]} {i j k h p N : ℕ}

open Hankel
omit [CharZero K] [IsAlgClosed K]

structure Rank (G : Plane K) (j : ℕ) : Prop where
  bound : Bound (axis 1) G j
  monic : (border G).Monic
  degree : (border G).natDegree = j

theorem Rank.top (e : Rank G j) : (border G).coeff j = 1 := by
  rw [← e.degree, coeff_natDegree, e.monic.leadingCoeff]

theorem Rank.weight (e : Rank G 4) (j p : ℕ) :
    Rank (y K^j*G^p) (j+4*p) := by
  refine ⟨(((bound_y K (axis 1)).pow j).mul (e.bound.pow p)).mono ?_,?_,?_⟩
  · simp [axis]
    omega
  · rw [map_mul,map_pow,map_pow,border_y]
    exact (monic_X_pow _).mul (e.monic.pow _)
  rw [map_mul,map_pow,map_pow,border_y,
    natDegree_mul (monic_X_pow j).ne_zero (e.monic.pow p).ne_zero,
    natDegree_X_pow,natDegree_pow,e.degree,mul_comm p]

def weights (G : Plane K) (i : Fin h) := y K^(i.val%4)*G^(i.val/4)

theorem Rank.weights_rank (e : Rank G 4) (i : Fin h) : Rank (weights G i) i.val := by
  simpa only [weights,Nat.mod_add_div] using e.weight (i.val%4) (i.val/4)

theorem Rank.free (e : Rank G 4) (h : ℕ) : FreeBorder (weights G : Fin h → _) := by
  classical
  intro v hv
  by_contra! hn
  obtain ⟨i,hi⟩ := hn
  let s := Finset.univ.filter fun i => v i ≠ 0
  have he : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image Fin.val he
  have hx := congrArg (fun D : K[X] => D.coeff j.val) hv
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem j (Finset.mem_univ j),
      coeff_C_mul,(e.weights_rank j).top,mul_one,coeff_zero] at hx
  · exact (Finset.mem_filter.mp hj).2 hx
  intro k _ hk
  by_cases hne : v k = 0
  · simp [hne]
  have hu := hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ k,hne⟩)
  rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by
    rw [(e.weights_rank k).degree]
    exact lt_of_le_of_ne hu (fun he => hk (Fin.ext he))),mul_zero]

def Before (M : ℕ → K[X]) (i : ℕ) := ∀ j ≤ 22, X^i ∣ M j

theorem first_at {F : K[X]} (h : X^i ∣ F) : At i F (F.coeff i) := by
  obtain ⟨R,rfl⟩ := h
  exact ⟨_,rfl,by simpa using ((coeff_X_pow_mul R i 0).trans (coeff_zero_eq_eval_zero R)).symm⟩

theorem Input.small (s : Input P Q B f J M) (hi : i ≤ 16)
    (hm : Before M i) (hj : j ≤ 11) (hji : 34+j < 3*i) :
    (M j).coeff i = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let H := Matrix.of fun a b : Fin (j+1) => (M (a.val+b.val)).coeff i
    have hd := At.det (A := principal M (j+1)) (G := H)
      (r := fun _ => i) (s := fun _ => 0)
      (fun a b => first_at (hm (a.val+b.val) (by omega)))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,add_zero] at hd
    have he := s.vanish (h := j+1) (i := (j+1)*i) (by omega)
      (lt_of_le_of_lt (Nat.mul_le_mul (show j+1 ≤ 12 by omega) hi) (by decide))
      (by nlinarith only [Nat.mul_lt_mul_of_pos_left hji (Nat.succ_pos j)])
      (by omega) (by obtain ⟨R,hr,_⟩ := hd; exact ⟨R,hr⟩)
    have hz : H.det = 0 := hd.coeff.symm.trans he
    have ht : (H.submatrix id Fin.revPerm).IsLowerTriangular := by
      intro a b hab
      change (M (a.val+(Fin.rev b).val)).coeff i = 0
      rw [Fin.val_rev]
      change a.val < b.val at hab
      exact ih _ (by omega) (by omega) (by omega)
    by_contra hn
    have hv := Matrix.det_permute' Fin.revPerm H
    rw [hz,mul_zero,Matrix.det_of_isLowerTriangular _ ht] at hv
    refine Finset.prod_ne_zero_iff.mpr ?_ hv
    intro a _
    change (M (a.val+(Fin.rev a).val)).coeff i ≠ 0
    rwa [Fin.val_rev,show a.val+(j+1-(a.val+1)) = j by omega]

end J2.ThreeNinetyEight.ExtraEleven
