module

public import J2.SevenPairs.Auxiliary
public import J2.Good.Primitive
public import J2.Good.Specialize
public import J2.Good.Closed

/-! # Reduction at seventeen excludes the multiplicity triple six, nine, one -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l r p : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z : K}
  {i j k m n q : ℕ}

theorem deg_scale (ha : a ≠ 0) (f : K[X]) : (Good.dilate a f).natDegree = f.natDegree := by
  by_cases hf : f = 0
  · simp [hf]
  apply le_antisymm (dilate_degree ..)
  apply le_natDegree_of_ne_zero
  rw [coeff_dilate,coeff_natDegree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (pow_ne_zero _ ha)

theorem Model.scale (h : Model f g) (ha : a ≠ 0) : Model (Good.dilate a f) (Good.dilate a g) := by
  obtain ⟨c,hc,he⟩ := h.source
  refine ⟨by simp [coeff_dilate,h.f0],by simp [coeff_dilate,h.g0],
    (deg_scale ha _).trans h.df,(deg_scale ha _).trans h.dg,
    ⟨c*a^17,mul_ne_zero hc (pow_ne_zero _ ha),?_⟩,?_⟩
  · rw [← bracket_eq,bracket_dilate,bracket_eq,he,map_mul,map_pow,dilate_C,dilate_X,
      mul_pow,← mul_assoc,← map_pow,← map_mul]
  obtain ⟨E,v,hE,hv,hd⟩ := h.cube
  refine ⟨Good.dilate a E,v,(dilate_degree ..).trans hE,hv,?_⟩
  simpa only [map_sub,map_mul,map_pow,dilate_C] using map_dvd (Good.dilate a) hd

structure Special (f g l : K[X]) : Prop extends Balance 3 2 17 f g l where
  df : f.natDegree ≤ 7
  dg : g.natDegree ≤ 10
  dl : l.natDegree ≤ 4
  active : f ≠ 1 ∨ g ≠ 1 ∨ l ≠ 1
  extra : l ∣ (X*derivative l)^2-(17:K[X])^2*f

theorem Model.reduce [CharZero K] [IsAlgClosed K] (h : Model f g) (A : ValuationSubring K) :
    ∃ p q F G L, Model p q ∧ RedPoly A p F ∧ RedPoly A q G ∧ Special F G L := by
  obtain ⟨c,hc,he⟩ := h.source
  obtain ⟨l,hl,hd⟩ := Good.balance (by decide) (by decide) (by decide) h.f0 h.g0 hc he
  rw [h.df,h.dg] at hd
  have dl : l.natDegree ≤ 4 := by omega
  let o : Fin 3 → K[X] := ![f,g,l]
  have hb (i : Fin 3) : (o i).natDegree ≤ 10 := by
    fin_cases i
    · exact h.df.le.trans (by decide)
    · exact h.dg.le
    · exact dl.trans (by decide)
  have hb₀ (i : Fin 3) : (o i).coeff 0 = 1 := by
    fin_cases i
    · exact h.f0
    · exact h.g0
    · exact hl.l0
  obtain ⟨a,w,ha,hw,i,j,hj,hx⟩ := integral_family A o hb hb₀ ⟨0,h.df.trans_ne (by decide)⟩
  let φ := residue A
  have hr (i : Fin 3) : RedPoly A (Good.dilate a (o i)) ((w i).map φ) :=
    ⟨_,hw i,rfl⟩
  have hs : Balance 3 2 17 (w 0) (w 1) (w 2) := by
    apply Balance.of_map A.subtype A.subtype_injective
    rw [hw,hw,hw]
    exact hl.dilation a
  have hh := hs.map φ
  refine ⟨_,_,_,_,_,h.scale ha,hr 0,hr 1,hh,(hr 0).degree ((h.scale ha).df.le),
    (hr 1).degree ((h.scale ha).dg.le),(hr 2).degree ((dilate_degree _ _).trans dl),?_,?_⟩
  · by_contra! hu
    have ht : (w i).map φ = 1 := by
      fin_cases i
      · exact hu.1
      · exact hu.2.1
      · exact hu.2.2
    have := congrArg (fun u => coeff u j) ht
    simp [hx,coeff_one,hj] at this
  exact (hr 2).dvd_of_ne ((((RedPoly.var A).mul (hr 2).deriv).pow 2).sub
    (((RedPoly.ofNat A 17).pow 2).mul (hr 0))) (Good.ne_zero hh.l0)
    ((h.scale ha).auxiliary (hl.dilation a))

variable [CharP K 17]

theorem Special.orders (h : Special f g l) (z : K) :
    (f.rootMultiplicity z = 0 ∧ g.rootMultiplicity z = 0 ∧ l.rootMultiplicity z = 0) ∨
    (f.rootMultiplicity z = 1 ∧ g.rootMultiplicity z = 10 ∧ l.rootMultiplicity z = 3) ∨
    (f.rootMultiplicity z = 7 ∧ g.rootMultiplicity z = 2 ∧ l.rootMultiplicity z = 4) := by
  have hp := CharP.cast_eq_zero (K[X]) 17
  have he := h.first
  have hh := h.second
  rw [hp,zero_mul,eq_comm,mul_eq_zero] at he
  rw [hp,zero_mul,zero_mul,zero_sub,neg_eq_zero] at hh
  have hn := Good.ne_zero h.l0
  have ht := he.resolve_right hn
  rw [bracket_eq,theta_eq,mul_eq_zero] at ht hh
  have hfg := Good.orders 17 3 2 (Good.ne_zero h.f0) (Good.ne_zero h.g0)
    (by linear_combination sub_eq_zero.mp (ht.resolve_left X_ne_zero)) z
  have hgl := Good.orders 17 2 1 (Good.ne_zero h.g0) hn
    (by linear_combination sub_eq_zero.mp (hh.resolve_left X_ne_zero)) z
  have hf := (order_le_degree f z).trans h.df
  have hg := (order_le_degree g z).trans h.dg
  have hl := (order_le_degree l z).trans h.dl
  have hv : l.rootMultiplicity z ≠ 1 := by
    intro hu
    have hz := (rootMultiplicity_pos hn).mp (by omega : 0 < l.rootMultiplicity z)
    have hz' : z ≠ 0 := fun h' => one_ne_zero (by
      rw [← h.l0,coeff_zero_eq_eval_zero]; exact h' ▸ hz)
    have hu' : ¬(derivative l).IsRoot z := fun h' =>
      (Nat.not_lt.mpr hu.le) ((one_lt_rootMultiplicity_iff_isRoot hn).mpr ⟨hz,h'⟩)
    have hw := (dvd_iff_isRoot.mpr hz).trans h.extra
    have hy := dvd_iff_isRoot.mp hw
    have hp' : (17:K[X]) = 0 := by exact_mod_cast hp
    rw [IsRoot,hp',zero_pow (by decide),zero_mul,sub_zero,eval_pow,eval_mul,eval_X] at hy
    exact pow_ne_zero _ (mul_ne_zero hz' hu') hy
  rw [one_mul,Nat.mod_eq_of_lt (show l.rootMultiplicity z < 17 by omega)] at hgl
  have h₁ : 3*f.rootMultiplicity z = l.rootMultiplicity z ∨
      3*f.rootMultiplicity z = l.rootMultiplicity z+17 := by omega
  have h₂ : 2*g.rootMultiplicity z = l.rootMultiplicity z ∨
      2*g.rootMultiplicity z = l.rootMultiplicity z+17 := by omega
  have hi : l.rootMultiplicity z = 0 ∨ l.rootMultiplicity z = 2 ∨
      l.rootMultiplicity z = 3 ∨ l.rootMultiplicity z = 4 := by omega
  rcases hi with h|h|h|h <;> omega

omit [CharP K 17] in
theorem pure_factor (hf : f ≠ 0) (hd : f.natDegree ≤ n) (hz : f.rootMultiplicity z = n) :
    ∃ a : K, a ≠ 0 ∧ f = C a*(X-C z)^n := by
  obtain ⟨p,hp,hn⟩ := order_factor hf z
  rw [hz] at hp
  have hu : p ≠ 0 := fun h => hn (by rw [h,eval_zero])
  have hd' := hd
  rw [hp,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hu,natDegree_pow,
    natDegree_X_sub_C,mul_one] at hd'
  rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)] at hp hn
  rw [eval_C] at hn
  exact ⟨_,hn,hp.trans (mul_comm ..)⟩

theorem Special.shapes [IsAlgClosed K] (h : Special f g l) :
    (f.natDegree = 1 ∧ g.natDegree = 10) ∨
    (∃ z a b : K, z ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      f = C a*(X-C z)^7 ∧ g = C b*(X-C z)^2) := by
  obtain ⟨z,hz,hz'⟩ : ∃ z : K, z ≠ 0 ∧ 0 < l.rootMultiplicity z := by
    rcases h.active with a|b|d
    · obtain ⟨z,hz,hn⟩ := get_root h.f0 a
      exact ⟨z,hz,by have := h.orders z; omega⟩
    · obtain ⟨z,hz,hn⟩ := get_root h.g0 b
      exact ⟨z,hz,by have := h.orders z; omega⟩
    exact get_root h.l0 d
  have hs (t : K) (ht : z ≠ t) : f.rootMultiplicity t = 0 ∧ g.rootMultiplicity t = 0 := by
    have := (Cover.two_orders (Good.ne_zero h.l0) ht).trans h.dl
    have := h.orders z
    have := h.orders t
    omega
  have hf := Good.single h.f0 hz (fun t ht => (hs t ht).1)
  have hg := Good.single h.g0 hz (fun t ht => (hs t ht).2)
  have hu : (Good.linear (-z⁻¹)).natDegree = 1 := by
    rw [Good.linear,natDegree_add_eq_right_of_natDegree_lt (by
      rw [natDegree_one,natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero hz)),natDegree_X]; decide),
      natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero hz)),natDegree_X]
  have df : f.natDegree = f.rootMultiplicity z := by
    conv_lhs => rw [hf,natDegree_pow,hu,mul_one]
  have dg : g.natDegree = g.rootMultiplicity z := by
    conv_lhs => rw [hg,natDegree_pow,hu,mul_one]
  rcases h.orders z with he|he|he
  · omega
  · exact .inl ⟨df.trans he.1,dg.trans he.2.1⟩
  obtain ⟨a,ha,ha'⟩ := pure_factor (Good.ne_zero h.f0) h.df he.1
  obtain ⟨b,hb,hb'⟩ := pure_factor (Good.ne_zero h.g0) (dg.trans he.2.1).le he.2.1
  exact .inr ⟨z,a,b,hz,ha,hb,ha',hb'⟩

end J2.SevenPairs
