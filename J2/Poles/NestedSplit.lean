module

public import J2.Poles.NestedCap
public import J2.Cluster.Unique
public import J2.Cluster.Normalized
public import J2.Cover.Orbit

/-! # Recognizing a unique large child at the first integral split -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue Cluster Opposite

variable {K : Type*} [Field K] {P Q H : Plane K} {r s D c k d e j : ℕ}
    {f S : Polynomial K} {a : K}

theorem clock_unit (h : Clock e d f S a) : ∃ T, Clock e d f T 1 := by
  refine ⟨C a⁻¹*S,h.pos,h.den,h.nz,one_ne_zero,?_⟩
  rw [derivative_mul,derivative_C,map_one]
  have hv : C a⁻¹*C a = 1 := by rw [← map_mul,inv_mul_cancel₀ h.source,map_one]
  linear_combination C a⁻¹*h.eqn+f*hv

def oneChild (r s D c k d e j : ℕ) : Bool :=
  (live r s D c D 0 1 k).all fun p =>
    decide (p.a = 1 ∧ p.b = 1 ∧ p.d = d ∧ p.e = e ∧
      (p.zero = j ∨ j ∈ p.orders) ∧ (p.zero ≤ 1 ∨ k < p.zero+j)) &&
    p.orders.all (fun i => decide (i ≤ 1 ∨ k < i+j))

theorem Face.shear {i : ℕ} (h : Face r s D c k P Q f a) (z : K) (hi : 0 < i) :
    Face r s D c k (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) f a := by
  have ht := h.move (u := C z*X^i) (by simp [hi.ne'])
  have he : translateY (C z*X^i) = subst (x K) (shiftY i z) := by
    rw [translateY,map_mul,along_C,map_pow,along_X]; rfl
  rw [he] at ht
  exact ht

theorem diagonal_shift {i : ℕ} {d : ℤ} (h : Bound (dir (-1) 1) P d) (z : K) :
    Bound (dir (-1) 1) (subst (x K) (shiftY i z) P) d :=
  h.subst (bound_x K _) (bound_shiftY (by simp) z)

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem normalized_child {i j : ℕ} (h : Chart P Q r s D c k) (t : Tie P Q r s k i j)
    (u : Cut r s D c k i j d e) (g : Split P Q H r s k i j) :
    ∃ a b J : K, a ≠ 0 ∧ b ≠ 0 ∧ Face r s d e k
      (MvPolynomial.C a*focus i j (r*k) P) (MvPolynomial.C b*focus i j (s*k) Q)
        (GD.unitLeading (col H)) J := by
  obtain ⟨hm,hd,⟨α,hα,hp⟩,⟨β,hβ,hq⟩⟩ := g.normalized t
  obtain ⟨J,hJ,hj⟩ := Cluster.source h t u
  obtain ⟨T,hT,_⟩ := h.clock t u g
  refine ⟨α⁻¹,β⁻¹,α⁻¹*β⁻¹*J,inv_ne_zero hα,inv_ne_zero hβ,h.left,h.right,h.coprime,
    u.dp,u.bound,hm,hd,clock_unit (GD.unit_clock hT),?_,?_,by positivity,?_⟩
  · rw [map_mul,border_C,hp,← mul_assoc,← map_mul,inv_mul_cancel₀ hα,map_one,one_mul]
  · rw [map_mul,border_C,hq,← mul_assoc,← map_mul,inv_mul_cancel₀ hβ,map_one,one_mul]
  rw [localJac_scale,hj,← mul_assoc,← map_mul]

theorem single_nested (h : Chart P Q r s D c k)
    (ht : Sieve.gridEnd r s D c 0 1 k = false) (hs : oneChild r s D c k d e j = true)
    {A : Plane K → Plane K → Prop}
    (ha : ∀ {U V : Plane K} {f : Polynomial K} {J : K}, Face r s d e k U V f J →
      f.rootMultiplicity 0 = j → (∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1) →
      Bound (dir (-1) 1) U (↑(r*k:ℕ)) → Bound (dir (-1) 1) V (↑(s*k:ℕ)) → A U V) :
    Nested P Q (r*k) (s*k) A := by
  obtain ⟨U,V,a,b,d',e',path,h',t,u,he|⟨hlt,H,g,hm⟩⟩ := h.resolve
  · exact absurd (h'.gridEnd t u he (grid_one _) (grid_one _)) (by simp [ht])
  obtain ⟨L,ho,hL⟩ := Cluster.split h' (n := D) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t u hlt g hm
  have hc := List.all_eq_true.mp hs _ hL
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨rfl,rfl,rfl,rfl,hz,hh⟩,hl⟩ := hc
  obtain ⟨hu,hw⟩ := Sixfold.same path t (by decide)
  subst U V
  have hp : Bound (inward 1 1) P (-(↑(r*k:ℕ):ℤ)) := by simpa using t.first
  have hq : Bound (inward 1 1) Q (-(↑(s*k:ℕ):ℤ)) := by simpa using t.second
  obtain ⟨α,β,J,hα,_,hf⟩ := normalized_child h t u g
  let f := GD.unitLeading (col H)
  obtain ⟨z,hz⟩ : ∃ z : K, f.rootMultiplicity z = j := by
    rcases hz with hz|hz
    · exact ⟨0,ho.order_zero.trans hz⟩
    obtain ⟨x,_,hx⟩ := Cluster.realize (g.col_ne t.bp) ho hz
    exact ⟨x,(GD.unit_order (g.col_ne t.bp) x).trans hx⟩
  refine ⟨hp,hq,α,β,z,hα,ha (f := f.comp (X+C z)) (J := J) ?_ ?_ ?_
    (child_right hp) (child_right hq)⟩
  · simpa only [child,center,map_mul,subst_C] using hf.translate z
  · rw [order_comp hf.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,hz]
  intro x hx
  rw [order_comp hf.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  have hv := Cover.two_orders hf.monic.ne_zero (show x+z ≠ z by simpa using hx)
  rw [hf.degree,hz] at hv
  by_cases hu : x+z = 0
  · rw [hu,ho.order_zero] at hv ⊢
    omega
  rw [ho.order hu,pow_one] at hv ⊢
  by_contra! hn
  have hh' := of_decide_eq_true (List.all_eq_true.mp hl _ ((masses_mem L).mpr
    ⟨x+z,(GD.root_mem ho.ne).mpr (by omega),rfl⟩))
  omega

end J2.Poles
