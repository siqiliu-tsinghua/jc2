module

public import J2.Simple34.Higher
public import J2.RatioMoment.Angle
public import J2.ThreeCycle.Split
public import J2.RatioMoment.Orbit
public import J2.Cover.Recover
public import J2.Path.Apply

/-! # The two cubic orbits cannot cancel in the fifth numerator power -/

@[expose] public section
noncomputable section
namespace J2.Simple34
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f L : K[X]} {z v J : K}

variable {u x y : K}

open OneThirtyTwo (cluster)
open ThreeCycle

theorem at_cube (h : Face 3 4 3 5 6 P Q f J) (hf : f = cluster u*cluster v)
    (hz : f.rootMultiplicity z = 1) (he : z^3 = u)
    (hv : Value (center z (P^3)) (center z (Q^5)) 9 120 32 x) :
    36^2*x*(27*u^2*(u-v)^3) = -25*(3*J)^2 := by
  rw [map_pow,map_pow] at hv
  obtain ⟨_,_,_,_,t,hd,hr,ht,hu⟩ := RatioMoment.angle h hz (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 8 3) rfl (d := 1) rfl (by decide) (by decide)
    rfl (by decide) hv
  have hs := fifth t (by simp [h.jn]) hd hr ht
  have hh : (eval z (derivative f))^3 = 27*u^2*(u-v)^3 := by
    have hx : eval z (derivative f) = 3*z^2*(u-v) := by
      simp [hf,cluster,derivative_mul,derivative_pow,he]
    rw [hx,mul_pow,mul_pow,← pow_mul z,show z^(2*3) = u^2 by rw [← he,← pow_mul]]
    norm_num
  rw [hu rfl,hh] at hs
  simpa using hs

omit [IsAlgClosed K] in
theorem no_cancellation (hv : v ≠ 0) (hn : u ≠ v) (he : (u+v)^2 = 6*u*v)
    (hj : J ≠ 0) (hx : 36^2*x*(27*u^2*(u-v)^3) = -25*(3*J)^2)
    (hy : 36^2*y*(27*v^2*(v-u)^3) = -25*(3*J)^2) (hxy : 0 = 3*(x+y)) : False := by
  have h₀ : -25*(3*J)^2 ≠ 0 := by simp [hj]
  have hr : x ≠ 0 := fun h => h₀ (by rw [← hx,h]; ring)
  rw [show y = -x by linear_combination -hxy/3] at hy
  have hs : u^2 = v^2 := by
    apply mul_left_cancel₀ (show 36^2*x*(27*(u-v)^3) ≠ 0 by simp [hr,sub_ne_zero.mpr hn])
    linear_combination hx-hy
  rw [(sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left hn,neg_add_cancel,zero_pow (by decide)] at he
  exact mul_ne_zero (mul_ne_zero (by norm_num : (6:K) ≠ 0) (neg_ne_zero.mpr hv)) hv he.symm

theorem cycles (h : Face 3 4 3 5 6 P Q f J) (ho : Orbits f L 3 0)
    (hl : Opposite.masses L = [1,1])
    (cp : Cover.Character 2 3 0 P) (cq : Cover.Character 2 3 0 Q)
    (hi : AtIndex (P^3) (Q^5) 54 120 32 0) : False := by
  classical
  have hs : f.Separable := by
    apply (nodup_roots_iff_of_splits h.monic.ne_zero (IsAlgClosed.splits _)).mp
    apply Multiset.nodup_iff_count_le_one.mpr
    intro w
    rw [count_roots]
    by_cases hz : w = 0
    · rw [hz,ho.order_zero]; decide
    rw [ho.order hz]
    by_contra! hn
    have ht := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr
      (by omega : 0 < L.rootMultiplicity (w^3)),rfl⟩
    simp [hl] at ht
    omega
  obtain ⟨S,hS⟩ := h.clock
  obtain ⟨u,v,D,hu,hv,hD,hn,he,hf⟩ := OneThirtyTwo.two_orbits hS h.degree hs (by
    intro i h₀ h₃ h₆
    by_cases hm : 6 < i
    · exact coeff_eq_zero_of_natDegree_lt (by rw [h.degree]; exact hm)
    rw [ho.split,pow_zero,one_mul,coeff_expand (by decide : 0 < 3),ite_eq_right (by omega)])
  have hm (t : K) : (cluster t).Monic := monic_X_pow_sub_C _ (by decide)
  have h₁ := h.monic.leadingCoeff
  rw [hf,leadingCoeff_mul,leadingCoeff_C,((hm u).mul (hm v)).leadingCoeff,mul_one] at h₁
  rw [h₁,map_one,one_mul] at hf
  obtain ⟨l,a⟩ := cycle hu
  obtain ⟨m,b⟩ := cycle hv
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (show 0 < l.length by rw [a.length]; decide)
  obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos (show 0 < m.length by rw [b.length]; decide)
  have hr (t : K) (ht : t ∈ l++m) : f.rootMultiplicity t = 1 := by
    apply le_antisymm (rootMultiplicity_le_one_of_separable hs _)
    apply (rootMultiplicity_pos h.monic.ne_zero).mpr
    rw [IsRoot,hf,eval_mul]
    rcases List.mem_append.mp ht with hl|hl
    · simp [cluster,a.roots _ hl]
    simp [cluster,b.roots _ hl]
  have hp : border (P^3) = C 1*f^9 := by rw [map_pow,h.first,← pow_mul,map_one,one_mul]
  obtain ⟨p,q,hp,hq,hh⟩ := collect a b hn hp one_ne_zero h.monic h.degree hr
    (cp.pow 3) (cq.pow 5) hi (by decide) (by decide) (by decide) hz hw
  exact no_cancellation hv hn he h.jn
    (at_cube h hf (hr z (List.mem_append_left _ hz)) (a.roots _ hz) hp)
    (at_cube h (hf.trans (mul_comm _ _)) (hr w (List.mem_append_right _ hw)) (b.roots _ hw) hq) hh

theorem sixfold (g : Routed P Q H z 3 4 63 21 63 21 7 2 21 5 6 ⟨63,21,[]⟩) : False := by
  obtain ⟨P,Q,h,hp,hv⟩ := RatioMoment.orbit g.toBranch
    (p := 3) (q := 5) (a := 1) (e := 3) (l := 4) (i := 234) (N := 1024)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide)
  obtain ⟨U,V,a,b,d,e,path,c,t,u,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (c.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split c (transfer hp path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt s hm
  rw [show live 3 4 21 5 21 0 1 6 = [⟨10,3,3,5,0,[1,1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩ := hl
  rw [h₀] at ho
  obtain ⟨α,β,J,ha,_,hf⟩ := c.split_coordinates t u s
  apply cycles hf ho h₁
  · exact (t.first.focus_character t.bp (by decide : 3 ∣ 10+2) (by decide)).scale _
  · exact (t.second.focus_character t.bp (by decide : 3 ∣ 10+2) (by decide)).scale _
  exact ((path.ratio hv (by decide)).next_ratio (by decide) t.ap t.bp t.first
    t.second (j := 32) (M := 120) rfl (by decide)).scale_ratio ha β

end J2.Simple34
