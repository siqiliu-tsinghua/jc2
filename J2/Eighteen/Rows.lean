module

public import J2.Eighteen.Tilt

/-! # Returned rows of degrees two and three, or six and nine -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open MvPolynomial TwoRoots TwoRoots.Coords

variable {K : Type*} [Field K] {P Q U V H : Plane K} {J u L a c z : K} {r p : ℕ}

theorem wide_jac (s : Coords K) (hp : Bound (mixed 3 1) U 6) (hq : Bound (mixed 3 1) V 9)
    (hj : jac U V = C J*s.first) :
    localJac 6 9 (s.finish 6 U) (s.finish 9 V) =
      x K^10*target s.u s.L s.a s.c (-J*s.t) := by
  have he : localJac 0 0 U V = -x K*jac U V := by
    simp only [localJac,radial,Int.cast_zero,jac]; ring
  rw [hj,first] at he
  have h : mixed 3 1 = inward (-3) 1 := by
    funext i
    fin_cases i <;> norm_num
  have hx : localJac 0 0 U V =
      C (-J)*(x K^2*y K^0) + C (-J*s.t)*(x K^1*y K^1) + C (-J*s.c)*(x K^1*y K^0) := by
    rw [he]; simp; ring
  rw [h] at hp hq
  have hh := reindex_inward hp hq 0 0
  rw [mul_zero,zero_add,zero_add,Int.cast_one,one_mul,hx,map_add,map_add,
    reindex_xy,reindex_xy,reindex_xy] at hh
  rw [finish,finish,localJac_subst_y,h,target_eq]
  norm_num at hh ⊢
  rw [hh]
  have ht : pderiv 1 s.last = 1 := by simp [last,x,y]
  rw [ht,mul_one]
  simp only [map_add,map_mul,map_pow,subst_C,subst_x,subst_y,last,map_neg]
  linear_combination (C J*x K^14+C J*C s.c*x K^13)*s.unit_C

structure Rows (r : ℕ) (P Q : Plane K) (J u L a c : K) : Prop where
  allowed : r = 0 ∨ r = 4
  small : Slab r 1 2 P
  big : Slab r 1 3 Q
  a₀ : (border P).coeff 0 = 0
  b₀ : (border Q).coeff 0 = 0
  c₀ : (coeffX P 1).coeff 0 = u*(border P).coeff 1
  jn : J ≠ 0
  an : a ≠ 0
  source : localJac 2 3 P Q = target u L a c J

structure Wide (P Q : Plane K) (s : Coords K) (J : K) : Prop where
  small : Slab 1 3 2 P
  big : Slab 1 3 3 Q
  jn : J ≠ 0
  source : localJac 6 9 P Q = x K^10*target s.u s.L s.a s.c J
  bottom : entry P 0 2 ≠ 0
  from_small : ∃ U, Bound (mixed 3 1) U 6 ∧ P = s.finish 6 U
  from_big : ∃ V, Bound (mixed 3 1) V 9 ∧ Q = s.finish 9 V

theorem rows [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 96 2 3 72 24 4 1 24 3 18) :
    (∃ (r : ℕ) (U V : Plane K) (J u L a c : K), Rows r U V J u L a c) ∨
    ∃ (U V : Plane K) (s : Coords K) (J : K), Wide U V s J := by
  obtain ⟨s,A,B,F,G,J,r,p,hJ,hp,hq,ht,hu,hF,hG,hbot,hf,hg,ha,hb,hj⟩ := coordinates h
  have hs := hF.slab hf rfl ha hp ht
  have hl := hG.slab hg rfl hb hq hu
  have hx := hF.tilt hf rfl s
  have hy := hG.tilt hg rfl s
  have hw := s.tilt_jac hj
  have hn := mul_ne_zero (neg_ne_zero.mpr hJ) s.tn
  rcases hF.allowed with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨0,_,_,_,_,_,_,_,.inl rfl,hs,hl,s.constant _ (by decide),
      s.constant _ (by decide),s.linear _,hn,s.an,s.finish_jac hx hy hw⟩
  · exact Or.inr ⟨_,_,s,_,hs,hl,hn,wide_jac s hx hy hw,hF.bottom hf (hbot rfl) s,
      ⟨_,hx,rfl⟩,⟨_,hy,rfl⟩⟩
  exact Or.inl ⟨4,_,_,_,_,_,_,_,.inr rfl,hs,hl,s.constant _ (by decide),
    s.constant _ (by decide),s.linear _,hn,s.an,s.finish_jac hx hy hw⟩

end J2.Eighteen
