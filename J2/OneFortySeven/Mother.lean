module

public import J2.OneFortySeven.Moments
public import J2.OneFortySeven.Frame

/-! # Normalizing the common height-six column -/

@[expose] public section
noncomputable section
namespace J2.OneFortySeven
open GD Polynomial

variable {K : Type*} [Field K] {r : ℕ} {f S : Polynomial K} {w g : K}

def Shape (r : ℕ) (g : K) : Prop := (r = 2 ∧ 2*g^2+g+2 = 0) ∨ (r = 3 ∧ g = 0)

def mother (r : ℕ) (g : K) : Polynomial K :=
  X^(r+2)*(1+X)*(1+C g*X)

theorem light_orders (hr : r = 2 ∨ r = 3) (hf : f ≠ 0) (hd : f.natDegree = 6)
    (h₀ : f.rootMultiplicity 0 = 1) (hw : f.rootMultiplicity w = r+2) (hn : w ≠ 0)
    (z : K) (hz : z ≠ w) : f.rootMultiplicity z ≤ 1 := by
  obtain ⟨q,hq,hqn⟩ := order_factor hf w
  have hq' : q ≠ 0 := fun he => hf (by rw [hq,he,mul_zero])
  have hx := pow_ne_zero (r+2) (X_sub_C_ne_zero w)
  rw [hw] at hq
  rw [hq,natDegree_mul hx hq',natDegree_pow,natDegree_X_sub_C,mul_one] at hd
  rw [hq,rootMultiplicity_mul (mul_ne_zero hx hq'),
    rootMultiplicity_eq_zero (by simp [hn]),zero_add] at h₀
  rw [hq,rootMultiplicity_mul (mul_ne_zero hx hq'),
    rootMultiplicity_eq_zero (by simp [sub_ne_zero.mpr hz]),zero_add]
  have hl := order_le_degree q z
  by_cases hc : q.natDegree ≤ 1
  · omega
  have := not_full_of_order hq' (show 0 < q.rootMultiplicity 0 by omega) (by omega) z
  omega

variable [CharZero K]

theorem scale_monic (hr : r = 2 ∨ r = 3) (h : Clock 2 3 f S 1) (hf : f.Monic)
    (hd : f.natDegree = 6) (h₀ : f.rootMultiplicity 0 = 1)
    (hw : f.rootMultiplicity w = r+2) (hn : w ≠ 0) :
    ∃ g a : K, Shape r g ∧ a ≠ 0 ∧ f.comp (C w*X+C w) = C a * mother r g := by
  rcases hr with rfl|rfl
  · obtain ⟨t,ht,ht',he⟩ := three_roots hf hd h₀ hw hn
    have hwt := sub_ne_zero.mpr ht'.symm
    refine ⟨w/(w-t),w^5*(w-t),.inl ⟨rfl,quadratic h hf hd he hn ht ht'⟩,
      mul_ne_zero (pow_ne_zero _ hn) hwt,?_⟩
    have hq := congrArg (C : K →+* Polynomial K) (div_mul_cancel₀ w hwt)
    rw [map_mul,map_sub] at hq
    rw [he,mul_comp,mul_comp,pow_comp,sub_comp,sub_comp,X_comp,C_comp,C_comp,
      mother,map_mul,map_pow,map_sub]
    norm_num
    linear_combination -C w^5*X^5*(1+X)*hq
  · refine ⟨0,w^6,.inr ⟨rfl,rfl⟩,pow_ne_zero _ hn,?_⟩
    rw [two_roots hf hn (a := 1) (b := 5) hd h₀ hw,mul_comp,pow_comp,pow_comp,
      sub_comp,X_comp,C_comp,mother,map_pow,map_zero]
    norm_num
    ring

theorem scale_mother (hr : r = 2 ∨ r = 3) (h : Clock 2 3 f S 1) (hd : f.natDegree = 6)
    (h₀ : f.rootMultiplicity 0 = 1) (hw : f.rootMultiplicity w = r+2) (hn : w ≠ 0) :
    ∃ g a : K, Shape r g ∧ a ≠ 0 ∧ f.comp (C w*X+C w) = C a * mother r g ∧
      (mother r g).natDegree = 6 ∧ (mother r g).rootMultiplicity 0 = r+2 ∧
      ∀ z : K, z ≠ 0 → (mother r g).rootMultiplicity z ≤ 1 := by
  obtain ⟨g,b,hg,hb,he⟩ := scale_monic hr (unit_clock h) (unit_monic h.nz)
    ((unit_degree h.nz).trans hd) ((unit_order h.nz 0).trans h₀) ((unit_order h.nz w).trans hw) hn
  have hl := leadingCoeff_ne_zero.mpr h.nz
  let a := f.leadingCoeff*b
  have ha := mul_ne_zero hl hb
  have he' : f.comp (C w*X+C w) = C a * mother r g := by
    unfold a
    rw [map_mul,mul_assoc,← he,unitLeading,mul_comp,C_comp,
      mul_comm (C f.leadingCoeff),mul_assoc,← map_mul,inv_mul_cancel₀ hl,map_one,mul_one]
  have h₁ : (mother r g).natDegree = 6 := by
    rw [← natDegree_C_mul ha,← he',natDegree_comp,hd,
      natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,natDegree_C_mul_X _ hn]; decide),
      natDegree_C_mul_X _ hn]
  have h₂ : mother r g ≠ 0 := fun hz => by rw [hz,natDegree_zero] at h₁; contradiction
  have hm (z : K) : (mother r g).rootMultiplicity z = f.rootMultiplicity (w*z+w) := by
    rw [← rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (isUnit_iff_ne_zero.mpr hn),he',
      rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) h₂),rootMultiplicity_C,zero_add]
  refine ⟨g,a,hg,ha,he',h₁,by rw [hm,mul_zero,zero_add,hw],fun z hz => ?_⟩
  rw [hm]
  exact light_orders hr h.nz hd h₀ hw hn _ (by simpa using mul_ne_zero hn hz)

end J2.OneFortySeven
