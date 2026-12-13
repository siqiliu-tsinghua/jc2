module

public import J2.Eightfold.Forward
public import J2.Eightfold.Shape

/-! # Exclusion of the (33,12) column in degrees (90,135) -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] {P Q R S T L H : Plane K} {f G : Polynomial K}
  {J z : K} {F : Family K} {e : ℕ}

theorem quartic_block (hd : F.poly.natDegree = 4) (hs : F.step = 10)
    (hp : Bound (axis 0) P (↑(3*e:ℕ))) (hq : Level (dir 1 1) P (12*e))
    (hl : Bound (inward 1 3) P (-↑(8*e:ℕ)))
    (ht : border P = (X^8*F.poly)^e) : Block (revX (3*e) P) e F := by
  apply block hp hl ht
  intro i j hj hi
  rw [hd,hs]
  rcases hi with rfl|hi
  · omega
  have hh := hq _ hi
  rw [wt_dir,dir_one,idx_left,idx_right] at hh
  omega

variable [CharZero K] [IsAlgClosed K]

theorem Data.family (h : Data P Q R f J) :
    ∃ F : Family K, F.Simple ∧ F.poly.natDegree = 4 ∧ F.step = 10 ∧ f = X^8*F.poly := by
  obtain ⟨M,hm,hd,hn,he⟩ := h.mother
  refine ⟨⟨M,10,hn⟩,?_,hd,rfl,he⟩
  intro z hz
  have h₁ : z ≠ 0 := fun h₀ => hn (h₀ ▸ hz)
  have h₂ : (border P).rootMultiplicity z = 2*M.rootMultiplicity z := by
    rw [h.first,order_pow h.monic.ne_zero,he,rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) hm.ne_zero),
      rootMultiplicity_eq_zero (by rw [IsRoot,eval_X_pow]; exact pow_ne_zero 8 h₁),zero_add]
  have h₃ := order_le_degree M z
  have h₄ := (rootMultiplicity_pos hm.ne_zero).mpr hz
  have h₅ := h.small (z := z) (by omega)
  obtain ⟨B,hB,hb⟩ := order_factor hm.ne_zero z
  rw [show M.rootMultiplicity z = 1 by omega,pow_one] at hB
  change (derivative M).eval z ≠ 0
  rw [hB,derivative_mul,derivative_X_sub_C]
  simpa using hb

theorem no_table (h : Small S T L F J G) (hF : F.Simple) (hd : F.poly.natDegree = 4)
    (hs : F.step = 10) (hj : J ≠ 0) : False := by
  obtain ⟨W,V,A,p,d,hw,_,hA,hp,he,hV,hb⟩ := h.relation hF (by omega) (by omega) hj
  exact aux_impossible hd (show V.natDegree = 3 by omega) he hj fun _ _ hr h₀ =>
    shape hd hw (by omega) hA hp hr h₀

theorem Data.no_box (h : Data P Q R f J) (b : Box P Q) : False := by
  obtain ⟨F,hF,hd,hs,hf⟩ := h.family
  have ht : Top (dir 1 1) P 24 := top_of_mem b.diagonal h.vertex (by simp [wt_idx])
  obtain ⟨a,ha,ha'⟩ := h.guide (by decide) (by decide) ht
  have hp := quartic_block (e := 2) hd hs b.first b.diagonal b.lowP (h.first.trans (by rw [hf]))
  have hq := quartic_block (e := 3) hd hs b.second (ha.bound.mono (by norm_num; omega))
    b.lowQ (h.second.trans (by rw [hf]))
  have hj := revX_jac h.equation b.first b.second
  obtain ⟨_,_,h₁,h₂⟩ := scaled_pair hp hq hj
  obtain ⟨_,_,_,_,hh⟩ := NinetyNine.Eight.small h₁ h₂ hj
  exact no_table hh hF hd hs h.jn

theorem exclude (h : Branch P Q H z 45 2 3 33 12 3 1 3 2 8) : False := by
  obtain ⟨_,_,_,_,_,hh⟩ := input h
  obtain ⟨_,_,_,ht,hb⟩ := hh.support
  exact ht.no_box hb

end J2.Eightfold
