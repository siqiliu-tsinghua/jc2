module

public import J2.ThreeNinetyOne.FourCheck
public import J2.ThreeNinetyOne.FourBasis
public import J2.ThreeNinetyOne.SeventhMoments
public import J2.MomentOrder.Column
public import J2.Path.Apply

/-! # The two quadruple roots of the 66/12 column -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.FourPair
open Polynomial Residue Poles Seventh MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f S L T : K[X]} {a b v J : K}

open scoped Classical

theorem factor (hc : Clock 5 6 f S 1) (hf : f.Monic) (hd : f.natDegree = 12)
    (hm : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 4)
    (hs : group f 4 = {a,b}) (hn : a ≠ b) :
    ∃ L T : K[X], L.natDegree = 4 ∧ T.natDegree ≤ 4 ∧
      f = ((X-C a)*(X-C b))^4*L ∧ bracket a b L T = 1 := by
  obtain ⟨L,hL,he,hz⟩ := group_factor hf (by decide : 0 < 4)
  have hN := nodes_monic (group f 4)
  have hdeg : (nodes (group f 4)).natDegree = 2 := by rw [nodes_degree,hs]; simp [hn]
  have hl : L.natDegree = 4 := by
    rw [he,(hN.pow _).natDegree_mul hL,natDegree_pow,hdeg] at hd
    omega
  have hv : nodes (group f 4)*L ∣ S := by
    apply NinetyNine.Eight.dvd_orders (hN.mul hL).ne_zero
    intro z
    rw [rootMultiplicity_mul (hN.mul hL).ne_zero,nodes_order,hz]
    simp only [mem_group (by decide : 0 < 4)]
    by_cases ht : f.rootMultiplicity z = 0
    · simp [ht]
    have hr := (rootMultiplicity_pos hc.nonzero).mpr
      (hc.at_root ((rootMultiplicity_pos hc.nz).mp (Nat.pos_of_ne_zero ht))).1
    have := hm z
    split <;> omega
  obtain ⟨T,hT⟩ := hv
  have ht : T.natDegree ≤ 4 := by
    have hu : S.natDegree ≤ 10 := by
      by_contra! hi
      have := hc.degree (by omega) (by omega)
      omega
    have h₀ : T ≠ 0 := by intro hz; apply hc.nonzero; rw [hT,hz,mul_zero]
    rw [hT,natDegree_mul (hN.mul hL).ne_zero h₀,hN.natDegree_mul hL,hl,hdeg] at hu
    omega
  have hx : nodes (group f 4) = (X-C a)*(X-C b) := by
    rw [hs,nodes,Finset.prod_pair hn]
  rw [hx] at he hT
  refine ⟨L,T,hl,ht,he,?_⟩
  have hh := hc.eqn
  rw [he,hT] at hh
  simp only [derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C,sub_zero,
    map_one,one_mul,mul_one] at hh
  norm_num [map_ofNat] at hh
  apply mul_left_cancel₀ hc.nz
  rw [he,bracket]
  linear_combination hh

omit [CharZero K] [IsAlgClosed K] in
theorem local_unit (hf : f = ((X-C a)*(X-C b))^4*L) :
    J2.amplitude f 4 a = (a-b)^4*L.eval a := by
  rw [mul_pow,mul_assoc] at hf
  rw [amplitude_factor hf,eval_mul,eval_pow,eval_sub,eval_X,eval_C]

omit [IsAlgClosed K] in
theorem conflict (hn : a ≠ b) (hl : L.natDegree = 4) (ht : T.natDegree ≤ 4)
    (hf : f = ((X-C a)*(X-C b))^4*L) (he : bracket a b L T = 1)
    (hu : FourLaw J (J2.amplitude f 4 a) v)
    (hw : FourLaw J (J2.amplitude f 4 b) (-v)) : False := by
  have hf' : f = ((X-C b)*(X-C a))^4*L := by rw [hf,mul_comm (X-C a)]
  rw [local_unit hf] at hu
  rw [local_unit hf'] at hw
  obtain ⟨hv,x,hx,h₁⟩ := hu
  obtain ⟨_,y,hy,h₂⟩ := hw
  have ha : L.eval a ≠ 0 := by
    have hp := congrArg (eval a) he
    intro hz
    simp [bracket,hz] at hp
  apply no_pair hx hy _ (eliminate hn hl.le ht he)
  field_simp
  apply mul_left_cancel₀ (show 7*v^7*(a-b)^8 ≠ 0 by simp [hv,sub_ne_zero.mpr hn])
  linear_combination h₁-h₂

variable {P Q R H : Plane K} {z : K}

theorem finish (h : FullClass 4 5 6 5 12 7 4 1 P Q R f J) : False := by
  have ht : Test 4 5 6 5 12 7 4 7 5 2 128 7 1 := by constructor <;> decide +kernel
  obtain ⟨w,hw,hm⟩ := Seventh.moments h.toData ht h.masses
  have law (x : K) (hx : x ∈ group f 4) : FourLaw J (J2.amplitude f 4 x) (w x) := by
    obtain ⟨A,B,h₁,h₂⟩ := hm x hx
    norm_num at h₁
    exact Seventh.four h₁ h.jn h₂
  have h₀ := (mem_group (by decide : 0 < 4)).mpr h.root
  have hn := Small360.interp_nonzero hw h₀ (law _ h₀).1
  have hc : (group f 4).card = 2 := by have := h.count; omega
  obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp hc
  have ha := law a (by rw [hs]; simp)
  have hb := law b (by rw [hs]; simp)
  have hh := hw 0 (by decide)
  rw [hs,Finset.sum_pair hab,pow_zero,pow_zero,one_mul,one_mul] at hh
  rw [eq_neg_of_add_eq_zero_right hh] at hb
  obtain ⟨S,hS⟩ := h.clock
  obtain ⟨L,T,hl,hT,hf,he⟩ := factor hS h.monic h.degree h.masses hs hab
  exact conflict hab hl hT hf he ha hb

theorem _root_.J2.ThreeNinetyOne.track10 (g : Routed P Q H z 4 5 66 12 66 12 6 1 6 5 4 ⟨66,6,[]⟩) :
    False := by
  obtain ⟨_,_,_,_,_,h⟩ := full_class g.toBranch (γ := 7) rfl rfl (l := 1)
    (by decide) (by decide) (by decide +kernel)
  exact finish h

end J2.ThreeNinetyOne.FourPair
