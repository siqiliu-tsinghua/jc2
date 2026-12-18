module

public import J2.Seven360.Double.Origin

/-! # The two other poles -/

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


open RationalMinors

omit [CharZero K] [IsAlgClosed K] in
theorem order_X (z : K) : (X : K[X]).rootMultiplicity z = if z = 0 then 1 else 0 := by
  split
  next he => subst z; exact simple_order (f := X) (by simp) (by simp)
  next he => exact rootMultiplicity_eq_zero (by simpa using he)

omit [CharZero K] [IsAlgClosed K] in
theorem scalar_dvd (hf : f ≠ 0) (hg : M ≠ 0) (hd : f ∣ M)
    (he : M.natDegree ≤ f.natDegree) : ∃ a : K, a ≠ 0 ∧ M = C a*f := by
  obtain ⟨U,rfl⟩ := hd
  have hu := right_ne_zero_of_mul hg
  rw [natDegree_mul hf hu] at he
  have hh := eq_C_of_natDegree_eq_zero (show U.natDegree = 0 by omega)
  refine ⟨U.coeff 0,fun h => hu (by rw [hh,h,map_zero]),?_⟩
  rw [← hh,mul_comm]

theorem places (g : Route P Q H z) (h : Horizontal P Q T 2 3 100 20)
    (p : Rows P Q 40 6 A L') (ha : A ≠ 0) :
    let s := group (row T) 12
    0 ∉ s ∧ s.card = 2 ∧ (∀ t : K, t ≠ 0 → t ∉ s → (row T).rootMultiplicity t = 0) ∧
      ∃ a : K, a ≠ 0 ∧ L' 1*X^8*nodes s = C a*(A*slice P 40) := by
  let s := group (row T) 12
  have h₀ : (row T).rootMultiplicity 0 = 76 := h.order_zero g.centered
  have hz : 0 ∉ s := fun he => by
    have := (mem_group (by decide : 0 < 12)).mp he
    omega
  have hn := (nodes_monic s).ne_zero
  have hx : ∀ n : ℕ, (X:K[X])^n ≠ 0 := fun _ => pow_ne_zero _ X_ne_zero
  have hF := mul_ne_zero (hx 76) (pow_ne_zero 12 hn)
  have hf : X^76*nodes s^12 ∣ row T := by
    apply GD.dvd_of_orders hF
    intro t
    rw [rootMultiplicity_mul hF,order_pow X_ne_zero,order_pow hn,order_X,nodes_order]
    by_cases he : t = 0
    · subst t; simp [hz,h₀]
    by_cases hm : t ∈ s
    · simp [he,hm,(mem_group (by decide : 0 < 12)).mp hm]
    simp [he,hm]
  have hdeg : (X^76*nodes s^12).natDegree = 76+12*s.card := by
    rw [natDegree_mul (hx 76) (pow_ne_zero 12 hn),natDegree_X_pow,natDegree_pow,nodes_degree]
  have hs := natDegree_le_of_dvd hf h.ne
  rw [hdeg,h.degree] at hs
  obtain ⟨hb,hu,ho⟩ := origin g h p ha
  have hd := mul_ne_zero ha h.top_orders.1
  obtain ⟨W,hw,hw'⟩ := p 1 (by decide)
  have hw'' := hw'.trans_ne hu
  have hz' : Below P Q 40 1 := by
    apply Below.of_monomials
    intro i hi
    rw [show i = 0 by omega]
    obtain ⟨R,hR,e⟩ := p 0 (by decide)
    exact ⟨A,R,ha,hR,e.trans hb⟩
  have hinf := MomentOrder.infinity hw hz' (h.minimal.horizontal h.left).bound
    (by decide) ha h.top_orders.1 hw'' h.minimal.keller (b := 1) (by
      rw [h.top_orders.2.1]
      exact total_bound h.data.left) (by decide : 0 < 5) (by rw [h.top_orders.2.1])
  rw [hw'] at hinf
  have hw₁ := mul_ne_zero hu (hx 8)
  have hw₂ := mul_ne_zero hw₁ hn
  have hdiv : A*slice P 40 ∣ L' 1*X^8*nodes s := by
    apply GD.dvd_of_orders hd
    intro t
    rw [rootMultiplicity_mul hw₂,rootMultiplicity_mul hw₁,order_pow X_ne_zero,
      order_X,nodes_order]
    by_cases he : t = 0
    · subst t; simp [ho,hz]
    have ht := choices g h he
    have hv := h.top_orders.2.2 t
    have hh := MomentOrder.finite hw hz' (h.minimal.horizontal h.left).bound
      (h.translate t).minimal.keller hd hw'' (hv.trans_lt (by omega))
    rw [hw'] at hh
    have hm : t ∈ s ↔ (row T).rootMultiplicity t = 12 := mem_group (by decide : 0 < 12)
    simp only [ite_eq_right he,hm]
    norm_num at hv hh ⊢
    split <;> omega
  have hg : (L' 1*X^8*nodes s).natDegree = (L' 1).natDegree+8+s.card := by
    rw [natDegree_mul hw₁ hn,natDegree_mul hu (hx 8),natDegree_X_pow,nodes_degree]
  have hl := natDegree_le_of_dvd hdiv hw₂
  rw [hg] at hl
  refine ⟨hz,show s.card = 2 by omega,?_,scalar_dvd hd hw₂ hdiv (by rw [hg]; omega)⟩
  intro t ht ht'
  obtain ⟨c,hc,hc'⟩ := scalar_dvd hF h.ne hf (by rw [hdeg,h.degree]; omega)
  rw [hc',rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hF),rootMultiplicity_C,
    rootMultiplicity_mul hF,order_pow X_ne_zero,order_pow hn,order_X,nodes_order]
  simp [ht,show t ∉ s from ht']

end Double

end J2.Seven360
