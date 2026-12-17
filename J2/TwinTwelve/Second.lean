module

public import J2.TwinTwelve.Six

/-! # The second expansion reaches index 35 and has order 35 on the finite axis -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial Residue Cover Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H : Plane K} {f : K[X]} {a b z J : K}
    {T W : Plane K} {g m : K[X]} {d i j n : ℕ} {p q w c : K}
    {F G : ℕ → Plane K → Plane K → Plane K}

/-- With the units normalized on the original column, the next
nonintegral index must be the source index on a sixfold daughter. -/
theorem second (h : Reduced 14 37 P U m) (h' : Reduced 8 20 T V g)
    (hP : border P = m^4) (hU : border U = m^5)
    (ha : m.rootMultiplicity a = 6) (hd : g.natDegree = 6) (hz : g.rootMultiplicity z = 3)
    (hp : zoom 1 1 (center a P) = x K^24*T)
    (hu : zoom 1 1 (center a U) = x K^30*V) :
    ∃ G t, Expansion 4 5 G ∧ First (G 14 P U) 35 t ∧ Law 14 280 37 m 35 t := by
  obtain ⟨c,hc⟩ := h.jac
  have hh : Normalized 4 5 14 37 P U m :=
    ⟨by decide,by decide,by decide,h.monic.ne_zero,hP,hU,_,hc⟩
  obtain ⟨G,i,t,eg,e,_,hi⟩ := hh.select (by decide) (by decide) (by decide)
  obtain ⟨j,t',e'⟩ := h'.exists_first eg
  have hl := h.law eg e
  have hl' := h'.law eg e'
  have hv := eg.zoom (show 1*14 = 6+8 by decide) hp hu
  obtain ⟨ht,ht'⟩ := transport (t := 20) (by decide : 0 < 1)
    (show 1*14 = 1*6+8 by decide) ha hd (eg.center e a) e' hv hl hl'
  have hb := hl'.bound
  have he := ht' (by omega)
  have hp' := hi (by omega)
  have hj : j = 20 := by
    by_contra hn
    have ho := hl'.orders (by omega) z
    rw [hz] at ho
    omega
  have heq : i = 35 := by omega
  subst i
  exact ⟨_,_,eg,e,hl⟩

structure TwoRows (P Q : Plane K) (F G : ℕ → Plane K → Plane K → Plane K)
    (U : Plane K) (q : K) : Prop where
  base : Expansion 2 3 F
  next : Expansion 4 5 G
  unit : q ≠ 0
  eq : MvPolynomial.C q*F 28 P Q = x K^98*U
  order : (border U).rootMultiplicity 0 = 10
  late : ∃ t, First (G 14 P U) 35 t ∧ t.rootMultiplicity 0 = 35

theorem Halves.rows (s : Halves (center a P) (center a Q) H z w)
    (h : Frame P Q f a b J) : ∃ F G U q, TwoRows P Q F G U q := by
  obtain ⟨F,U,V,m,g,ef,hf,hg,he,hu,hv,hd⟩ := s.columns h
  obtain ⟨q,hq,hU⟩ := hu.right
  have hp : zoom 1 1 (center a P) = x K^24*inner 2 a P := by
    have ht : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) (center a P) (-(↑(24:ℕ):ℤ)) :=
      s.tie.first
    exact zoom_eq ht
  have hy : zoom 1 1 (center a (MvPolynomial.C q⁻¹*U)) =
      x K^30*(MvPolynomial.C q⁻¹*V) := by
    rw [map_mul,map_mul,show zoom 1 1 (center a (MvPolynomial.C q⁻¹)) =
      MvPolynomial.C q⁻¹ by simp [zoom,center],hv,mul_left_comm]
  have ho := h.roots a rfl
  have h₀ := h.axis
  rw [hf,order_pow hu.monic.ne_zero] at ho h₀
  have h₁ := s.order
  have h₂ := (s.split.normalized s.tie).2.1
  rw [hg,order_pow hd.monic.ne_zero] at h₁
  rw [hg,natDegree_pow] at h₂
  have hn : border (MvPolynomial.C q⁻¹*U) = m^5 := by
    rw [map_mul,border_C,hU,← mul_assoc,← map_mul,inv_mul_cancel₀ hq,map_one,one_mul]
  obtain ⟨G,t,eg,e,l⟩ := TwinTwelve.second (hu.scale (inv_ne_zero hq)) (hd.scale (inv_ne_zero hq))
    (by rw [h.face.first,hf,← pow_mul]) hn (by omega) (by omega)
    (z := z) (by omega) hp hy
  have ht := l.orders (by decide) 0
  refine ⟨F,G,MvPolynomial.C q⁻¹*U,q⁻¹,ef,eg,inv_ne_zero hq,?_,?_,t,e,by omega⟩
  · rw [he,mul_left_comm]
  rw [hn,order_pow hu.monic.ne_zero]
  omega

end J2.TwinTwelve
