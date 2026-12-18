module

public import J2.Eleven372.Input
public import J2.GD.Positive.Theta
public import J2.GD.Orders
public import Mathlib.Tactic.ComputeDegree

/-! # The clock after removing the integral part of its expansion -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H T U V W : Plane K} {z w a b J u L v t : K} {f g M F A B G : K[X]}
    {i j k d n : ℕ}

def operator (F M G : K[X]) :=
  19*derivative F*M*G-F*derivative M*G-3*F*M*derivative G

theorem Pair.reduced (h : Pair P Q R f J a b) :
    ∃ G : K[X], G.natDegree = 12 ∧ operator (base K) (light a b) G = 1 := by
  have hs : nodes {0,1} = base K := by simp [nodes,base]; ring
  have hm : (base K).Monic := hs ▸ nodes_monic {0,1}
  have hb : (base K).natDegree = 2 := by rw [← hs,nodes_degree];simp
  have ht : light a b ≠ 0 := right_ne_zero_of_mul (h.factor ▸ h.monic.ne_zero)
  have hh := h.degree
  rw [h.factor,natDegree_mul (hm.pow _).ne_zero ht,natDegree_pow,hb] at hh
  obtain ⟨U,hu⟩ := h.clock
  have hn := mul_ne_zero hm.ne_zero ht
  have hz : base K*light a b ∣ f := by
    rw [h.factor]
    exact mul_dvd_mul (dvd_pow_self _ (by decide : 11 ≠ 0)) (dvd_refl _)
  have hd : base K*light a b ∣ U := by
    apply GD.dvd_of_orders hn
    intro z
    by_cases hr : (base K*light a b).IsRoot z
    · have ha := (rootMultiplicity_pos hu.nonzero).mpr
        (hu.at_root (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hr).trans hz))).1
      suffices (base K*light a b).rootMultiplicity z ≤ 1 from this.trans ha
      by_cases H : z ∈ ({0,1} : Finset K)
      · have he : (light a b).eval z ≠ 0 := by
          simp only [Finset.mem_insert,Finset.mem_singleton] at H
          rcases H with rfl|rfl
          · simpa [light,base] using h.nz
          simpa [light,base] using h.unit
        rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero he,add_zero,← hs,nodes_order,
          ite_eq_left H]
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at H
      exact ((le_rootMultiplicity_iff hu.nz).mpr
        ((pow_rootMultiplicity_dvd ..).trans hz)).trans (h.simple z H.1 H.2)
    rw [rootMultiplicity_eq_zero hr]
    omega
  obtain ⟨G,hG⟩ := hd
  have hg : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hu.nonzero)
  have hd' := natDegree_mul hn hg
  rw [← hG,natDegree_mul hm.ne_zero ht,hb] at hd'
  refine ⟨G,?_,?_⟩
  · have he := hu.degree (by rw [h.degree]; decide) (by omega)
    rw [h.degree,hd'] at he
    omega
  have he := hu.eqn
  rw [hG,h.factor,map_one,derivative_mul,derivative_pow,derivative_mul,derivative_mul,map_natCast] at he
  apply mul_left_cancel₀ hu.nz
  rw [h.factor]
  norm_num at he
  unfold operator
  linear_combination he

omit [CharZero K] [IsAlgClosed K] in
theorem operator_terms (a b : K) (G : K[X]) :
    operator (base K) (light a b) G =
      36*(X^3*G)+C (37*a-54)*(X^2*G)+C (38*b-18*(a-1))*(X*G)-C (19*b)*G-
      3*(X^3*GD.radial G+C (a-2)*(X^2*GD.radial G)+
        C (b-a+1)*(X*GD.radial G)-C b*GD.radial G) := by
  simp only [operator,base,light,GD.radial,derivative_pow,
    derivative_mul,derivative_X,derivative_C,map_sub,map_add,map_mul,map_one,map_ofNat]
  norm_num
  simp only [map_ofNat]
  ring

omit [IsAlgClosed K] in
theorem operator_degree (a b : K) (hg : G.natDegree < 12) (hn : G ≠ 0) :
    (operator (base K) (light a b) G).natDegree ≥ G.natDegree+3 := by
  apply le_natDegree_of_ne_zero
  rw [operator_terms]
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',
    coeff_X_mul,GD.radial_coeff,ite_eq_left (by omega : 3 ≤ G.natDegree+3),
    ite_eq_left (by omega : 2 ≤ G.natDegree+3),Nat.add_sub_cancel,
    show G.natDegree+3-2 = G.natDegree+1 by omega,
    coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < G.natDegree+1),
    coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < G.natDegree+2),
    coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < G.natDegree+3)]
  have ht : (36:K)-3*G.natDegree ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (show 36 ≠ 3*G.natDegree by omega)
  convert mul_ne_zero ht (leadingCoeff_ne_zero.mpr hn) using 1
  rw [← coeff_natDegree]
  ring

/-- Six binomial terms after the leading one. The operator telescopes on
the integral part of F⁶ (1+H/F)^{-1/3}. -/
def correction (F H : K[X]) :=
  -2187*F^5*H+1458*F^4*H^2-1134*F^3*H^3+945*F^2*H^4-819*F*H^5+728*H^6

omit [CharZero K] [IsAlgClosed K] in
theorem telescoping (F H : K[X]) :
    operator F (F+H) (6561*F^6+correction F H) =
      13832*H^6*(derivative F*H-F*derivative H) := by
  simp only [operator,correction,derivative_add,derivative_sub,derivative_mul,
    derivative_pow,derivative_ofNat,derivative_neg]
  norm_num
  simp only [map_ofNat]
  ring

omit [IsAlgClosed K] in
theorem short_clock (hd : G.natDegree = 12)
    (he : operator (base K) (light a b) G = 1) :
    ∃ (D : K[X]) (c : K), D.natDegree ≤ 5 ∧
      operator (base K) (light a b) D =
        (C a*X+C b)^6*(C a*X^2+2*C b*X-C b)+C c := by
  let H := C a*X+C b
  let F := base K
  let M := light a b
  have hF : F.natDegree = 2 ∧ F.Monic := by
    have hs : F = nodes {0,1} := by simp [nodes,F,base];ring
    rw [hs,nodes_degree]; exact ⟨by simp,nodes_monic _⟩
  have hh : H.natDegree ≤ 1 := by unfold H;compute_degree!
  have hc : (correction F H).natDegree ≤ 11 := by
    have := hF.1
    unfold correction
    compute_degree
    all_goals omega
  have hg : G.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro e;rw [e,natDegree_zero] at hd;omega)
  let k := 6561/G.leadingCoeff
  let U := 6561*F^6+correction F H-C k*G
  have hd' : U.natDegree < 12 := by
    apply GD.degree_drop _ _ (by decide)
    · have := hF.1
      exact (natDegree_sub_le ..).trans (max_le ((natDegree_add_le ..).trans
        (max_le (by compute_degree;omega) (by omega))) ((natDegree_C_mul_le ..).trans_eq hd))
    have hh' : (F^6).natDegree = 12 := by rw [natDegree_pow,hF.1]
    have hl := (hF.2.pow 6).coeff_natDegree
    rw [hh'] at hl
    rw [show U = _ from rfl,coeff_sub,coeff_add,coeff_ofNat_mul,hl,
      coeff_eq_zero_of_natDegree_lt (show (correction F H).natDegree < 12 by omega),
      coeff_C_mul,← hd,coeff_natDegree]
    rw [show k = _ from rfl,div_mul_cancel₀ _ hg]
    ring
  have hw : derivative F*H-F*derivative H = C a*X^2+2*C b*X-C b := by
    simp [F,H,base,derivative_pow]
    simp only [map_ofNat]
    ring
  have hM : F+H = M := by simp only [F,H,M,light,add_assoc]
  have hx := telescoping F H
  rw [hM,hw] at hx
  let D := C (13832:K)⁻¹*U
  have ht : operator F M D = H^6*(C a*X^2+2*C b*X-C b)+C (-(13832:K)⁻¹*k) := by
    change operator F M G = 1 at he
    have hi : C (13832:K)⁻¹*13832 = (1:K[X]) := by
      rw [← map_ofNat (C : K →+* K[X]) 13832,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
    unfold D U operator
    rw [derivative_C_mul,derivative_sub,derivative_C_mul,map_mul,map_neg]
    unfold operator at hx he
    linear_combination C (13832:K)⁻¹*hx - C (13832:K)⁻¹*C k*he +
      H^6*(C a*X^2+2*C b*X-C b)*hi
  refine ⟨D,_,?_,ht⟩
  by_cases hn : D = 0
  · rw [hn,natDegree_zero];decide
  have hl := operator_degree a b (G := D) ((natDegree_C_mul_le _ U).trans_lt hd') hn
  change D.natDegree+3 ≤ (operator F M D).natDegree at hl
  rw [ht] at hl
  have hb : (H^6*(C a*X^2+2*C b*X-C b)+C (-(13832:K)⁻¹*k)).natDegree ≤ 8 := by
    compute_degree
    all_goals omega
  omega

end J2.Eleven372
