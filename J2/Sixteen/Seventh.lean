module

public import J2.Sixteen.Nine
public import J2.Sixteen.Fractional
public import J2.Residue.ReadZoom
public import J2.Residue.ScaleZero

/-! # Both tests descend to the ninefold origin at slope six sevenths -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem scaled_grid {m : ℕ} (h : Bound (inward 6 7) P (-((6:ℤ)*m))) (v : K) :
    Grid (MvPolynomial.C v*focus 6 7 m P) 6 7 (-(6*(m:ℤ))) := by
  have ht := (grid_one P).zero_child h
  have hs := (grid_C v 6 7).mul ht
  simpa only [centerFace,focus,map_zero,add_zero,subst_id,AlgHom.id_apply,Nat.mul_zero,
    Nat.add_zero,mul_zero,zero_sub,zero_add,Nat.mul_one,Nat.cast_ofNat] using! hs

omit [CharZero K] [IsAlgClosed K] in
theorem quadratic (h : Tie P Q 2 3 16 6 7) (u : K)
    (hv : Value P (weight u*Q) 32 512 24 0) :
    AtIndex (focus 6 7 32 P) (weight u*focus 6 7 48 Q) 32 256 54 0 := by
  refine hv.zoom_to (by decide) h.ap h.bp h.first (n := 300) ?_ rfl (by decide)
  have he : zoom 6 7 Q = x K^288*focus 6 7 48 Q := zoom_eq (m := 288) (by
    norm_num
    simpa using h.second)
  rw [map_mul,he]
  simp only [weight,zoom,map_pow,map_sub,map_mul,subst_y,subst_C,subst_x]
  ring

theorem ramified (g : Face 2 3 44 22 16 P Q f J)
    (ho : Orbits f L 7 9) (hl : Opposite.masses L = [1])
    (hp : Grid P 6 7 (-192)) (hq : Grid Q 6 7 (-288))
    (hv : AtIndex P Q 32 256 45 0 ∨ (∀ a, AtIndex P (weight a*Q) 32 256 54 0)) : False := by
  have hh (z : K) (hn : z ≠ 0) : f.rootMultiplicity z ≤ 1 := by
    rw [ho.order hn]
    by_contra! he
    have ht := (Opposite.masses_mem L).mpr
      ⟨_,(GD.root_mem ho.ne).mpr (by omega : 0 < L.rootMultiplicity (z^7)),rfl⟩
    simp [hl] at ht
    omega
  obtain ⟨G,hG,_⟩ := order_factor g.monic.ne_zero 0
  rw [ho.order_zero,map_zero,sub_zero] at hG
  refine nine (g.at_zero ho.order_zero (by decide)) hp hq (v := G.eval 0) ?_ ?_ ?_
  · rw [g.first,hG,mul_pow,← pow_mul,show 18 = 0+9*2 by rfl,coeff_X_pow_mul,
      coeff_zero_eq_eval_zero,eval_pow]
  · rw [g.second,hG,mul_pow,← pow_mul,show 27 = 0+9*3 by rfl,coeff_X_pow_mul,
      coeff_zero_eq_eval_zero,eval_pow]
  rcases hv with hv|hv
  · left
    exact MomentOrder.at_heavy (i := 45) (N := 256) hv g.source.single one_ne_zero (by simpa using g.first)
      g.monic g.degree (by decide) (by decide) ho.order_zero (by decide) hh
      (by decide) (by decide) (by decide)
  right
  exact fun a => MomentOrder.at_heavy (i := 54) (N := 256) (hv a) (g.source.multiple _) one_ne_zero
    (by simpa using g.first) g.monic g.degree (by decide) (by decide) ho.order_zero
    (by decide) hh (by decide) (by decide) (by decide)

theorem seventh (h : Column P Q R f J b) (g : OnSlope P Q H 7 44 22)
    (ho : Orbits (GD.unitLeading (col H)) L 7 9) (hl : Opposite.masses L = [1]) : False := by
  have hn : entry R 21 39 ≠ 0 := by
    intro hz
    have hv := h.first_value
    rw [hz] at hv
    obtain ⟨α,β,J',ha,_,s⟩ := h.child g
    have ht := hv.next (by decide) g.tie.ap g.tie.bp g.tie.first g.tie.second
      (j := 45) (M := 256) rfl (by decide)
    exact ramified s ho hl (scaled_grid g.tie.first α) (scaled_grid g.tie.second β)
      (.inl (ht.scale_zero ha β))
  obtain ⟨U,V,T,t,w,hu⟩ := h.lower g (by decide) hn
  obtain ⟨α,β,J',ha,_,s⟩ := t.child w
  refine ramified s ho hl (scaled_grid w.tie.first α) (scaled_grid w.tie.second β) (.inr ?_)
  intro a
  rw [mul_left_comm (weight a)]
  exact (quadratic w.tie a (t.second_value hu a)).scale_zero ha β

end J2.Sixteen
