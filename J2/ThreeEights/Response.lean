module

public import J2.ThreeEights.Split
public import J2.ThreeEights.Clock
public import J2.Residue.AllRoots

/-! # Eliminating the separation between the sevenfold and simple roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeEights
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R T U V W A B : Plane K} {f g l L : K[X]} {u v w z a b c δ J : K}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [IsAlgClosed K]

def common (J c : K) := (J/17)^20/(-2048*J/(3315*c))^3

theorem response {x : K} (h : Face 2 3 12 4 24 P Q f J) (hz : f.rootMultiplicity z = 8)
    (hi : Index 2 3 12 56 P Q f 51) (e : CommonRow.Expansion 2 3 F)
    (ht : First (F 12 P Q) 51 g) (hl : Law 12 (2*3*12) 56 f 51 g)
    (hv : Value (center z P) (center z Q) 16 80 13 v)
    (hc : c ≠ 0) (hf : amplitude f 8 z = x^8) (hg' : amplitude g 14 z = c*x^14) :
    ∃ σ, Signal (common J c) x v σ := by
  obtain ⟨U,V,H,a,b,path,hg,t,hc',s,ha,hb,hne⟩ := resolve h hz hi
  have hs := stage h hz path hg t hc' s ha hb hne
  have ht' := (hv.shifts (by decide) path).next (by decide) t.ap t.bp t.first t.second
    (j := 4) (M := 30) (by decide) (by decide)
  obtain ⟨G,hG,hd,hcoeff⟩ := e.split_at (j := 17) (l := 14) ht hl (by decide)
    hz path hg t hc' s (p := a) (by rw [ha]; decide) (by rw [ha]; decide) rfl rfl
  have hm := mul_ne_zero (C_ne_zero.mpr hs.hu) (monic_pair a b).ne_zero
  have ho := source_equation e hm hs.first hs.second hs.hn hs.equation hG
  have hp := separation hne hs.hu rfl hd ho
  obtain ⟨σ,hσ,he,hw⟩ := hs.angle ht'
  have hn := hs.hu
  rw [hcoeff,hg',hf] at hp
  rw [hf] at hn hw
  have hx : x ≠ 0 := by intro h; simp [h] at hn
  have hr : -2048*J/(3315*c) = (a-b)^5*x^6 := by
    field_simp
    apply mul_left_cancel₀ hn
    linear_combination -hp
  refine ⟨σ,hx,hσ,he,?_⟩
  unfold common angle
  rw [hr]
  have hab := sub_ne_zero.mpr hne
  field_simp
  linear_combination congrArg (fun y : K => y^5) hw


omit [IsAlgClosed K] [CharZero K] in
theorem powers {x y : K} (h : l = (X-C z)*L) (ht : L.eval z = x)
    (hf : f = l^8) (hg : g = C y*l^14) :
    amplitude f 8 z = x^8 ∧ amplitude g 14 z = y*x^14 := by
  have h₁ : f = (X-C z)^8*L^8 := by rw [hf,h,mul_pow]
  have h₂ : g = (X-C z)^14*(C y*L^14) := by rw [hg,h,mul_pow]; ring
  rw [amplitude_factor h₁,amplitude_factor h₂,eval_mul,eval_C,eval_pow,eval_pow,ht]
  exact ⟨rfl,rfl⟩

theorem impossible (h : Data 2 3 12 4 24 6 P Q R f J)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h₀ : f.rootMultiplicity 0 = 8) (h₁ : f.rootMultiplicity a = 8)
    (h₂ : f.rootMultiplicity b = 8) (hi : Index 2 3 12 56 P Q f 51) : False := by
  have hv : AtIndex P Q 48 80 13 0 := by
    simpa only [pow_one] using h.table.power_vanish (i := 13) (j := 137)
      (G := 264) (H := 396) (p := 1) (by decide) (by decide) h.toFace.source
      (by decide) rfl rfl (by decide) rfl (by decide) 80
  have hp : border P = C 1*f^2 := by rw [h.first,map_one,one_mul]
  obtain ⟨w,hw,hh⟩ := AtIndex.all_roots (xs := [0,a,b]) hv hp one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide) (by simp [Ne.symm ha,Ne.symm hb,hab])
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> omega) (by simp [h₀,h₁,h₂])
  have hf : f = base a b^8 := by
    rw [three_exact h.monic h.degree ha hb hab h₀ h₁ h₂,base,mul_pow,mul_pow]
  obtain ⟨A,ht⟩ := h.clock
  rw [hf] at ht
  have hk := position ht ha hb hab
  obtain ⟨F,g,e,t,l⟩ := hi.witness
  have hd := l.degree
  rw [h.degree] at hd
  have hm (x : K) (hx : f.rootMultiplicity x = 8) : (GD.unitLeading g).rootMultiplicity x = 14 := by
    have := l.orders (by decide) x
    rw [hx] at this
    rw [GD.unit_order t.ne]; omega
  have hn := leadingCoeff_ne_zero.mpr t.ne
  have hg : g = C g.leadingCoeff * base a b ^ 14 := by
    have he := three_exact (GD.unit_monic t.ne) (by rw [GD.unit_degree t.ne]; omega)
      ha hb hab (hm _ h₀) (hm _ h₁) (hm _ h₂)
    rw [base,mul_pow,mul_pow,← he,GD.unitLeading]
    rw [mul_comm g,← mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]
  have useSite (x : K) (hx : x ∈ [0,a,b]) (ho : f.rootMultiplicity x = 8)
      (y : K) (M : K[X]) (hs : base a b = (X-C x)*M) (hm : M.eval x = y) :
      ∃ σ, Signal (common J g.leadingCoeff) y (w x) σ := by
    have hv' := hh x hx
    rw [ho] at hv'
    obtain ⟨hs₁,hs₂⟩ := powers hs hm hf hg
    exact response h.toFace ho hi e t l hv' hn hs₁ hs₂
  have hn' : common J g.leadingCoeff ≠ 0 := by
    exact div_ne_zero (pow_ne_zero _ (div_ne_zero h.jn (by norm_num)))
      (pow_ne_zero _ (div_ne_zero (mul_ne_zero (by norm_num) h.jn) (mul_ne_zero (by norm_num) hn)))
  have he := sub_ne_zero.mpr hab
  refine no_cancel (a := a*b) (b := a*(a-b)) (c := b*(b-a)) hn' hk
    (by field_simp) (by field_simp; ring) ?_ ?_ ?_ (u := w 0) (v := w a) (w := w b) ?_
  · exact useSite _ (by simp) h₀ _ ((X-C a)*(X-C b))
      (by simp [base,mul_assoc]) (by simp)
  · exact useSite _ (by simp) h₁ _ (X*(X-C b)) (by unfold base; ring) (by simp)
  · exact useSite _ (by simp) h₂ _ (X*(X-C a)) (by unfold base; ring) (by simp)
  simpa [add_assoc] using hw

end J2.ThreeEights
