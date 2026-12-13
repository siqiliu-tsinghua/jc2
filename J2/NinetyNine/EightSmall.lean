module

public import J2.NinetyNine.EightReduce

/-! # Depressing the cubic and constructing the common remainder table -/

@[expose] public section
noncomputable section
namespace J2.NinetyNine.Eight
open MvPolynomial Double.Cubic

variable {K : Type*} [Field K] {P Q U V S T L : Plane K} {α : Family K} {J : K} {G : Polynomial K}

def right (α : Family K) (J : K) (G : Polynomial K) :=
  C J*(along (α.poly^22)*moveY G)

structure Small (S T L : Plane K) (α : Family K) (J : K) (G : Polynomial K) : Prop extends Base S T L where
  level : Level (dir 1 α.step) S 3
  eqn : right α J G = C (3:K)*(br α 2 3 T L-br α 1 4 S (T^2-S*L))

theorem residual (ht : Bound (axis 1) T 2)
    (hr : Bound (axis 1) (T^2-S*L) 2) (c : K) (α : Family K) :
    Bound (axis 1) ((T+C c*along (s α)^2)^2-S*L) 2 := by
  let W := C c*along (s α)^2
  have hw : Bound (axis 1) W 0 := by unfold W; rw [← map_pow]; exact (along_bound _).C_mul _
  rw [show (T+C c*along (s α)^2)^2-S*L = T^2-S*L+T*W+T*W+W^2 by unfold W; ring]
  exact ((hr.add (ht.mul hw)).add (ht.mul hw)).add ((hw.pow 2).mono (by decide))

variable [CharZero K]

theorem depressed (hp : MonicY P 6) (hl : Level (dir 1 α.step) P 6)
    (hn : slice P 5 = 0) (hq : MonicY Q 9)
    (hj : br α 2 3 P Q = right α J G) : ∃ S T L, Small S T L α J G ∧
      ∃ c : K, S^2+C (2:K)*T = P+C c*along (s α)^2 := by
  obtain ⟨S,hs,hsw,h₀,hr⟩ := MonicY.square_root (m := 3) (γ := α.step) hp hl (by decide) hn
  let T := C (2:K)⁻¹*(P-S^2)
  have ht : Bound (axis 1) T 2 := hr.C_mul _
  have he : P = S^2+C (2:K)*T := by
    rw [show T = _ from rfl,← mul_assoc,← map_mul,mul_inv_cancel₀ (by norm_num),
      map_one,one_mul,add_sub_cancel]
  obtain ⟨L,hL,hr'⟩ := hs.divide (by decide) (ht.pow 2)
  have hb : Bound (axis 1) (br α 2 3 P Q) 4 := by
    rw [hj,right]
    exact (((along_bound _).mul (bound_moveY _)).C_mul _).mono (by decide)
  obtain ⟨c,hc⟩ := reduce hp hq he hs ht hL hr' hb
  have hw : Bound (axis 1) (C c*along (s α)^2) 0 := by
    rw [← map_pow]; exact (along_bound _).C_mul _
  refine ⟨S,T+C c*along (s α)^2,L,
    ⟨⟨hs,h₀,ht.add (hw.mono (by decide)),hL,residual ht hr' c α⟩,hsw,hj.symm.trans hc⟩,
    2*c,?_⟩
  rw [he,map_mul]
  ring

theorem small_lift (hp : Scaled U P 2 α) (hq : Scaled V Q 3 α)
    (hj : jac U V = -(C J*y K)) :
    ∃ S T L, ∃ G : Polynomial K, Small S T L α J G ∧
      ∃ c : K, subst (x K) (y K+along G) (S^2+C (2:K)*T) = P+C c*along (s α)^2 := by
  let G := Polynomial.C (6:K)⁻¹ * slice P 5
  have hG : G.natDegree ≤ α.step := by
    unfold G
    rw [Polynomial.natDegree_C_mul (by simp)]
    exact hp.level.slice_degree (by rw [dir_one]; norm_num; omega)
  have hv : Bound (dir 1 α.step) (moveY G) (dir 1 α.step 1) :=
    (bound_y _ _).sub (along_degree hG _)
  have hu : Bound (axis 1) (moveY G) (axis 1 1) := bound_moveY G
  have h₁ : MonicY (subst (x K) (moveY G) P) 6 :=
    ⟨hp.monic.bound.subst (bound_x _ _) hu,(hp.monic.bound.slice_moveY _).trans hp.monic.top⟩
  have h₂ : MonicY (subst (x K) (moveY G) Q) 9 :=
    ⟨hq.monic.bound.subst (bound_x _ _) hu,(hq.monic.bound.slice_moveY _).trans hq.monic.top⟩
  have hn : slice (subst (x K) (moveY G) P) 5 = 0 := by
    rw [Bound.slice_moveY_next (m := 5) hp.monic.bound hp.monic.top]
    have he : (6:Polynomial K)*G = slice P 5 := by
      rw [← map_ofNat (Polynomial.C : K →+* Polynomial K),show G = _ from rfl,
        ← mul_assoc,← map_mul,mul_inv_cancel₀ (by norm_num),map_one,one_mul]
    norm_num
    exact sub_eq_zero.mpr he.symm
  have he : br α 2 3 (subst (x K) (moveY G) P) (subst (x K) (moveY G) Q) = right α J G := by
    rw [br_move,br_scaled hp hq hj]
    simp [right,subst_along]
  obtain ⟨S,T,L,h,c,hc⟩ := depressed h₁ (hp.level.subst (bound_x _ _) hv) hn h₂ he
  refine ⟨S,T,L,G,h,c,?_⟩
  rw [hc,map_add,subst_subst,moveY,map_sub,subst_y,subst_along,add_sub_cancel_right,subst_x,
    subst_id,map_mul,subst_C,map_pow,subst_along]

theorem small (hp : Scaled U P 2 α) (hq : Scaled V Q 3 α)
    (hj : jac U V = -(C J*y K)) :
    ∃ S T L, ∃ G : Polynomial K, Small S T L α J G := by
  obtain ⟨S,T,L,G,h,_⟩ := small_lift hp hq hj
  exact ⟨S,T,L,G,h⟩

end J2.NinetyNine.Eight
