module

public import J2.Wide378.Thirty.Split
public import J2.Mother26.Sixth
public import J2.Residue.FirstIndex
public import J2.Residue.RootSum
public import J2.Residue.UnitLeading
public import J2.Residue.SelectRational
public import J2.Cover.Cyclic

/-! # The odd weight adds the two nonzero sixth residues -/

@[expose] public section
noncomputable section
namespace J2.Wide378.Thirty
open Polynomial Residue Cover Poles Cluster

variable {K : Type*} [Field K] {P Q H U V T R : Plane K}
    {a b z t w J : K} {f g L : K[X]} {m n e k i j l : ℕ}
variable [CharZero K] [IsAlgClosed K]

theorem Pair.before (h : Pair P Q f z J) (hi : i ≤ 5)
    (hv : AtIndex P Q 60 160 i w) : w = 0 := by
  obtain ⟨B,R,hr,rfl⟩ := hv
  by_contra hn
  obtain ⟨t,k,U,V,hk,_,hB,ht,hw,hb,he⟩ := hr.local_pole (by decide) (by omega : i < 160) hn
  rw [h.first,order_pow h.monic.ne_zero] at ht
  by_cases hc : t^2 = z^2
  · rw [h.roots _ hc] at ht
    clear hB
    subst k
    have ht := h.terminal hc
    exact he (Value.early ⟨U,V,hw,hb,rfl⟩ (by decide) ht.ap ht.bp ht.first ht.second
      (by omega) (by decide))
  have := h.rest t hc
  have hk' : k = 2 := by omega
  have hm := hw.weight hk hb (by omega : i+2*(2*6) < 160) he (h.source.centered t) (by omega)
  rw [hk'] at hm
  omega

theorem Pair.weighted (h : Pair P Q f z J)
    (hv : Value (center z P) (center z (y K*Q)) 22 160 6 0) : False := by
  have ht := h.terminal (t := z) rfl
  obtain ⟨W,hf,_⟩ := order_factor h.monic.ne_zero z
  rw [h.roots z rfl] at hf
  have ha := ht.endForm (h.chart (h.roots z rfl) (by decide)) .refl
    h.first h.second (h.centered z) hf (d := 1) rfl (by decide) rfl
  have hw : Vanishes (center z P) (center z (y K*Q^1)) 22 160 6 := by simpa [Vanishes] using hv
  obtain ⟨R,hr,h₀,hd⟩ := hw.unit_leading (by simpa using h.unit) (by decide) ht.ap ht.bp
    ht.first ht.second rfl (by decide) ha.da
  exact Mother26.residue ha (by simpa using h.jn) hr h₀ (by simpa using hd)

omit [CharZero K] [IsAlgClosed K] in
theorem character_y (h : Character 1 2 0 Q) : Character 1 2 1 (y K*Q) := by
  intro t ht
  have hn : t ≠ 0 := fun he => one_ne_zero (by rw [← ht,he]; simp)
  have hh := h t ht
  simp only [dilate,pow_zero,pow_one,inv_one,map_one,one_mul] at hh
  rw [dilate,pow_one,map_mul,subst_y,hh,← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel₀ hn,
    map_one,one_mul]

theorem Pair.pulse (h : Pair P Q f z J) (hp : Character 1 2 0 P) (hq : Character 1 2 0 Q)
    (hv : AtIndex P (y K*Q) 60 160 6 0) : False := by
  classical
  obtain ⟨F,hF,hw⟩ := AtIndex.root_sum (r := 2) (m := 30) hv (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hx (t : K) (ht : t^2 = z^2) :
      Value (center t P) (center t (y K*Q)) 22 160 6 (F t) := by
    have hh := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.roots t ht]; decide))
    rwa [h.roots _ ht] at hh
  have he : F z = F (-z) := agree hp (character_y hq) (by decide) (a := 1)
    (by decide) (by decide) (by decide) (by decide) h.unit (neg_sq z) (hx z rfl) (hx _ (neg_sq z))
  have hs : ({z,-z} : Finset K) ⊆ f.roots.toFinset := by
    intro t ht
    have hc : t^2 = z^2 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl <;> simp
    exact (GD.root_mem h.monic.ne_zero).mpr (by rw [h.roots _ hc]; decide)
  rw [← Finset.sum_subset hs,Finset.sum_pair (fun e => h.unit (by linear_combination e/2))] at hF
  · exact h.weighted (by rw [show (0:K) = F z by linear_combination -(he+hF)/2]; exact hx z rfl)
  intro t ht hn
  have hm := (GD.root_mem h.monic.ne_zero).mp ht
  have hc := h.rest t (by simpa [sq_eq_sq_iff_eq_or_eq_neg] using hn)
  obtain ⟨B,R,hr,hb,hv⟩ := hw _ ((rootMultiplicity_pos h.monic.ne_zero).mp hm)
  by_contra! h₀
  have hq' : RationalSource P (y K*Q) 12 18 3 :=
    ⟨P,1,12,by decide,(pow_one _).symm,rfl,h.source.multiple _⟩
  have := hr.rational_weight (by omega) hb (by decide : 6+2*12 < 160)
    (hv.trans_ne h₀) (hq'.centered t) (by omega)
  omega

end J2.Wide378.Thirty
