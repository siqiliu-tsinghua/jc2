module

public import J2.Seven360.Double.Spectrum

/-! # The two-thirds chart and its admissible spectrum -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


set_option maxHeartbeats 500000 in
omit [IsAlgClosed K] in
theorem local_shape (h : Keller P Q) (hp : Bound (dir (-3) 2) P 8)
    (hq : Bound (dir (-3) 2) Q 12) :
    ∃ J : K, J ≠ 0 ∧ localJac 8 12 (reindex (dir (-3) 2) 8 1 P)
      (reindex (dir (-3) 2) 12 1 Q) = MvPolynomial.C J*x K^21 := by
  obtain ⟨J,hn,hj⟩ := h
  have he : localJac 0 0 P Q = MvPolynomial.C (-J)*x K^1 := by
    simp only [localJac,radial,Int.cast_zero,zero_mul,map_neg]
    rw [← hj,jac]
    ring
  have hw : dir (-3) 2 = inward (-2) 3 := by simp [inward]
  rw [hw] at hp hq ⊢
  have h' := inward_source hp hq he
  norm_num at h'
  exact ⟨3*(-J),mul_ne_zero (by norm_num) (neg_ne_zero.mpr hn),by simpa using h'⟩

theorem finite_chart (h : Horizontal P Q T 2 3 100 20) (ht : (row T).rootMultiplicity z = 12) :
    let U := reindex (dir (-3) 2) 8 1 (translateX z P)
    let V := reindex (dir (-3) 2) 12 1 (translateX z Q)
    Bound (dir (-3) 2) (translateX z P) 8 ∧ Bound (dir (-3) 2) (translateX z Q) 12 ∧
      Bound (axis 1) U 40 ∧ (slice U 40).eval 0 ≠ 0 ∧ ∃ a, Spectrum U V a := by
  intro U V
  obtain ⟨p,q,l,t,hp,hq,he⟩ := twelve h ht
  have n := h.translate z
  obtain ⟨J,hJ,hj⟩ := local_shape n.minimal.keller hp hq
  have htop := h.top_orders.2.2 z
  rw [ht] at htop
  have hle : (slice (translateX z P) 40).coeff 24 ≠ 0 := by
    rw [slice_translateX]
    have hl := (RationalMinors.lowest h.top_orders.1 z).1
    rwa [htop] at hl
  refine ⟨hp,hq,reindex_y _ (n.minimal.horizontal n.left).bound,
    hp.dir_top (by decide) (by decide : (↑(24:ℕ):ℤ)*(-3)+↑(40:ℕ)*2 = 8) hle,?_⟩
  have hm : mixed (↑(2:ℕ)) (↑(3:ℕ)) = dir (-3) 2 := by funext k;fin_cases k <;> simp
  have hb : border U = faceCol (mixed (↑(2:ℕ)) (↑(3:ℕ)))
      (↑(2:ℕ)*((↑(2:ℕ):ℤ)*↑(20:ℕ)-↑(3:ℕ)*↑(12:ℕ))) (translateX z P) := by
    rw [hm]; exact hp.border_reindex _
  obtain ⟨M,hM,hd⟩ := t.column_orbits
  rw [← hb] at hM
  have horder : (border U).rootMultiplicity 0 = 2*q := by
    have hn := (expand_ne_zero hM.pp).mpr hM.ne
    rw [hM.split,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hn),
      order_pow X_ne_zero,order_X,ite_eq_left rfl,
      rootMultiplicity_eq_zero (by simpa [expand_eq_comp_X_pow,IsRoot,eval_comp] using hM.nz)]
    omega
  refine outer_spectrum hM (by omega) ?_ ?_ ?_ hj hJ
  · rw [hM.total]; omega
  · obtain ⟨H,c,d,_,hh,_,_,hc,_,he',_⟩ := t.toRising.mother n.minimal n.data
    have hh' : col H ≠ 0 := by
      intro h₀
      apply hM.full_ne
      rw [hb,faceCol,he',map_mul,map_pow,h₀];simp
    intro w
    rw [hb,faceCol,he',map_mul,map_pow,col_C,rootMultiplicity_mul
      (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hh')),rootMultiplicity_C,order_pow hh']
    omega
  rcases he with ht|⟨_,_,_,hl⟩
  · left;omega
  exact .inr ⟨by omega,scale_small hp hl⟩

end Double

end J2.Seven360
