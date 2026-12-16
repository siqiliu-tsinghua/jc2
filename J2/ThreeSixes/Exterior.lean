module

public import J2.NineTwelve.Exterior
public import J2.Cluster.Unique

/-! # The common index 45 and divisibility by twenty on every exterior face -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixes
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] {P Q R U V W A B H S T G E L : Plane K}
    {f g p q : K[X]} {z w t d a b c j J : K} {i k m n l : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [IsAlgClosed K]

theorem force (h : Face 2 3 10 4 20 P Q f J) (hz : f.rootMultiplicity z = 6)
    (h₀ : f.rootMultiplicity 0 = 2) (hi : Index 2 3 10 ((2+3)*10-4) P Q f i) :
    i = 45 := by
  obtain ⟨U,V,H,a,b,d,e,L,path,hu,t,cut,sp,ho,hh⟩ := hi.choices hz
    (h.chart hz (by decide))
    (parent_of_order (by decide) h.monic.ne_zero h.first (dvd_of_eq h₀) _)
    (by decide +kernel)
  have hc := (List.mem_filter.mp hh).1
  rw [show live 2 3 10 4 2 0 1 6 = [⟨1,2,14,7,0,[3]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hc
  obtain ⟨rfl,rfl,rfl,rfl,_,hm⟩ := hc
  obtain ⟨u,_,he⟩ := Cluster.realize (sp.col_ne t.bp) ho
    (show 3 ∈ Opposite.masses L by simp [hm])
  have := hi.exact_of_split hz path hu t cut sp (w := u) (by rw [he];decide)
    (by rw [he];decide) (by rw [he];decide)
  omega

omit [IsAlgClosed K] in
theorem outside_jac (h : Face 2 3 10 4 20 P Q f J) (e : Expansion 2 3 F)
    (hq : Guides P 20 Q 30 30) :
    Guides P 20 (localJac 20 60 P (F 10 P Q)) 76 30 := by
  obtain ⟨a,b,he⟩ := NineTwelve.corrected e 10 P Q
  rw [h.equation] at he
  intro w i j hw hi hp ht
  have hn : Q ≠ 0 := fun hz => pow_ne_zero 3 h.monic.ne_zero (by rw [← h.second,hz,map_zero])
  obtain ⟨l,hl⟩ := top_exists w hn
  have hu := hq hw hi hp hl
  have hk : Top w (2*Q) l := by
    rw [← map_ofNat MvPolynomial.C]
    exact hl.C_mul (by norm_num)
  have h₁ := (((bound_x K w).pow 10).mul hp.bound).C_mul a
  have h₂ := ((bound_x K w).pow (3*10)).C_mul b
  norm_num at h₁ h₂
  have h₃ : Top w (2*Q-MvPolynomial.C a*(x K^10*P)-MvPolynomial.C b*x K^(3*10)) l := by
    refine ⟨(hk.bound.sub (h₁.mono (by omega))).sub (h₂.mono (by omega)),?_⟩
    rw [map_sub,map_sub,h₁.face_zero (by omega : 10*w 0+i < l),
      h₂.face_zero (by omega : 30*w 0 < l),sub_zero,sub_zero]
    exact hk.ne
  have hx := (top_of_homogeneous (MvPolynomial.isWeightedHomogeneous_X K w 0)
    (MvPolynomial.X_ne_zero _)).pow 46
  norm_num at he
  rw [he] at ht
  have hh := ht.unique (h₃.mul (hx.C_mul h.jn))
  norm_num at hh
  omega

theorem outside_of_index (h : Face 2 3 10 4 20 P Q f J)
    (ht : f.rootMultiplicity 0 = 2) (hi : Index 2 3 10 46 P Q f i) (hlt : i < 46) :
    Guides P 20 Q 30 30 ∧ OuterOrders P 40 20 := by
  have hcase : i = 5 ∨ i = 15 ∨ i = 25 ∨ i = 35 ∨ i = 45 := by
    have hd := hi.dvd hlt 0
    rw [ht] at hd
    have := hi.primitive hlt
    omega
  obtain ⟨F,g,e,u,_⟩ := hi.witness
  have hf := pow_ne_zero 2 h.monic.ne_zero
  have hu : Tall P 20 4 (f^2) := by
    refine ⟨by decide,by decide,layer_border h.first hf _,not_full_of_order hf (z := 0) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero,ht]; decide
    · rw [order_pow h.monic.ne_zero,ht,natDegree_pow,h.degree]; decide
    rw [natDegree_pow,h.degree]; decide
  have h₀ := hu.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 30)
    h.jn (i := 46) (by decide) h.equation
  have lk := u.layer 60
  have lj := (e.jac (P := P) (r := 2) (D := 10) (q := 1) (by decide) (by decide)
    h.monic.ne_zero one_ne_zero (by rw [map_one,one_mul,h.second]) h.jn h.equation).layer 80
  norm_num at lk lj
  have hr : RowRel 20 (34-4) (f^2) (C (2*J)*f^3) := by
    simpa using scaled_rel 10 2 3 (1:K) (2*J) f
  have hd : Guides P 20 (localJac 20 60 P (F 10 P Q)) (20+60-4) (34-4) :=
    outside_jac h e h₀.1
  rw [map_mul] at hr
  have hg := hu.guide lk lj hr hd
  refine ⟨h₀.1,by decide,?_,?_⟩
  · apply MvPolynomial.mem_support_iff.mpr
    rw [← border_coeff,h.first,show 40 = (f^2).natDegree by
      rw [natDegree_pow,h.degree],coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf
  intro w a hw hx ha hp b
  have hi := (h₀.2 hw hx ha hp b).2
  have hj := hu.divides hg lk lj hd hw hx ha hp b
  rcases hcase with rfl|rfl|rfl|rfl|rfl <;> norm_num at hj <;> omega

theorem outside (h : Face 2 3 10 4 20 P Q f J)
    (hz : f.rootMultiplicity z = 6) (ht : f.rootMultiplicity 0 = 2) :
    Guides P 20 Q 30 30 ∧ OuterOrders P 40 20 := by
  obtain ⟨i,hi⟩ := CommonRow.index h (z := z) (by omega) (by omega)
  obtain rfl := force h hz ht hi
  exact outside_of_index h ht hi (by decide)

end J2.ThreeSixes
