module

public import J2.TwinTwelve.Seven
public import J2.CommonRow.Short
public import J2.Light.Reflect
public import J2.Transfer.Arc

/-! # The reciprocal chart with source of order seventeen -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open MvPolynomial Residue CommonRow

variable {K : Type*} [Field K] {P Q T S U V W : Plane K}
    {a b c d u v t r z J : K} {f g : Polynomial K} {m n e k i j : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

abbrev mirror (e : ℕ) := reindex (K := K) (axis 1) (↑(4*e:ℕ)) 0

theorem Sevens.border_mirror (h : Sevens e P f) : border (mirror e P) = f^e := by
  rw [← h.top]
  ext j
  rw [← slice_border,mirror,h.height.cross_slice,← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_reflect,Polynomial.revAt_le (Nat.zero_le _),Nat.sub_zero,
    coeffX_coeff,slice_coeff]

theorem Sevens.mirror_level (h : Sevens e P f) : Level (dir 1 1) (mirror e P) (5*e) := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := reindex_hit hv
  have hm := h.height w hw
  have hs := h.side w hw
  rw [wt_axis] at hm
  rw [wt_dir] at hs
  rw [wt_dir,idx_left,idx_right,wt_axis,dir_one]
  omega

theorem mirror_cap (e : ℕ) (P : Plane K) : Bound (axis 0) (mirror e P) (↑(4*e:ℕ)) := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := reindex_hit hv
  rw [wt_axis,idx_left,wt_axis]
  omega

theorem lower_quadratic (a t u c d : K) :
    ∃ R : Plane K, Bound (axis 1) R 1 ∧
      source a t u c d = C (a^2)⁻¹*(x K^7*y K^2)+R := by
  let L := C c*x K+C d*x K^2-C t
  have hx : Bound (axis 1) (x K) 0 := bound_x _ _
  have hy : Bound (axis 1) (y K) 1 := bound_y _ _
  have hl : Bound (axis 1) L 0 :=
    ((hx.C_mul _).add ((hx.pow 2).C_mul _)).sub (bound_C _ _)
  have ho : Bound (axis 1) (1 : Plane K) 0 := by simpa using bound_C (axis 1) (1:K)
  refine ⟨1+C (OneForty.β a u)*x K + C (a^2)⁻¹*(x K*(C (2:K)*((x K^3*y K)*L)+L^2)),?_,?_⟩
  · exact ((ho.add (hx.C_mul _)).mono (by decide)).add
      ((hx.mul (((((hx.pow 3).mul hy).mul hl).C_mul _).add
        ((hl.pow 2).mono (by decide)))).C_mul _)
  unfold L source word
  rw [map_ofNat]
  ring

theorem mirror_source (hp : Sevens 2 P f) (hq : Sevens 3 Q f)
    (ha : a ≠ 0) (hn : J ≠ 0) (hj : jac P Q = C J*source a t u c d) :
    ∃ g, First (localJac 8 12 (mirror 2 P) (mirror 3 Q)) 17 g := by
  have hw : mixed 1 0 = axis 1 := by funext i; fin_cases i <;> decide
  have h₁ : Bound (mixed 1 0) P 8 := hw.symm ▸ hp.height
  have h₂ : Bound (mixed 1 0) Q 12 := hw.symm ▸ hq.height
  have hh := reindex_mixed h₁ h₂
  rw [hw,Int.cast_one,neg_one_mul,hj] at hh
  obtain ⟨R,hr,he⟩ := lower_quadratic a t u c d
  let k := -J*(a^2)⁻¹
  have hk : k ≠ 0 := by simp [k,ha,hn]
  have he' : -(y K)*(C J*source a t u c d) =
      monomial (idx 7 3) k + C (-J)*(y K*R) := by
    rw [he,monomial_pair,idx_left,idx_right]
    simp only [k,map_mul,map_neg]
    ring
  have hb : Bound (axis 1) (C (-J)*(y K*R)) 2 :=
    ((bound_y _ _).mul hr).C_mul _
  change ∃ g, First (localJac 8 12 (reindex (axis 1) 8 0 P) (reindex (axis 1) 12 0 Q)) 17 g
  let A := reindex (axis 1) 2 0 (C (-J)*(y K*R))
  rw [hh,he',map_add,reindex_term,wt_axis,idx_left,idx_right,hb.reindex_raise (by decide)]
  refine ⟨Polynomial.C k*Polynomial.X^7,by simp [hk],C k*y K^7+x K*A,?_,by simp⟩
  change C k*(x K^17*y K^7)+x K^18*A = _
  ring

theorem mirror_normalized (hp : Sevens 2 P f) (hq : Sevens 3 Q f) (hf : Quintic f)
    (ha : a ≠ 0) (hn : J ≠ 0) (hj : jac P Q = C J*source a t u c d) :
    Normalized 2 3 4 17 (mirror 2 P) (mirror 3 Q) f :=
  ⟨by decide,by decide,by decide,hf.monic.ne_zero,hp.border_mirror,hq.border_mirror,
    mirror_source hp hq ha hn hj⟩

theorem no_seven [CharZero K] [IsAlgClosed K]
    (h : Frame P Q f a b J)
    (hg : Later (center a P) (center a Q) 2 1 4 3 7) : False := by
  obtain ⟨F,G,f,t,u,d,N,hn,hf,hp,hq,hj⟩ := h.seven hg
  have hm := mirror_normalized hp hq hf h.ne hn hj
  exact hm.short hf.monic hf.degree hf.simple (mirror_cap 2 F) (mirror_cap 3 G)
    hp.mirror_level (by decide) (by decide) (by decide)

end J2.TwinTwelve
