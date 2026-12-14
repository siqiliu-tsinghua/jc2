module

public import J2.TwentyOne.Five
public import J2.ThreeCycle.Collect
public import J2.Cluster.Normalized
public import J2.Cluster.Tree

/-! # Adding the two cubic orbits with a linear numerator -/

@[expose] public section
noncomputable section
namespace J2.TwentyOne
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}
variable [CharZero K] [IsAlgClosed K]

open ThreeCycle Opposite

omit [CharZero K] [IsAlgClosed K] in
theorem character (hq : Cover.Character 1 3 0 Q) : Cover.Character 1 3 1 (y K*Q) := by
  intro c hc
  have hh := hq c hc
  have hn : c ≠ 0 := fun he => by simp [he] at hc
  simp only [dilate,pow_zero,inv_one,map_one,one_mul,pow_one] at hh
  rw [dilate,pow_one,map_mul,subst_y,hh,← mul_assoc,← mul_assoc,← map_mul,
    inv_mul_cancel₀ hn,map_one,one_mul]

theorem cycles {L : Polynomial K} (hf : f.Monic) (hd : f.natDegree = 21)
    (ho : Orbits f L 3 0) (hl : masses L = [5,2])
    (ha : a ≠ 0) (hp : border P = C a*f^2)
    (cp : Cover.Character 1 3 0 P) (cq : Cover.Character 1 3 0 Q)
    (hs : Source P Q 24 36 4)
    (hc : ∀ z, f.rootMultiplicity z = 5 → Chart (center z P) (center z Q) 2 3 12 4 5)
    (hv : AtIndex P (y K*Q) 42 160 14 0) : False := by
  classical
  obtain ⟨u,hu,h₁⟩ := (masses_mem L).mp (show 5 ∈ masses L by simp [hl])
  obtain ⟨v,hv',h₂⟩ := (masses_mem L).mp (show 2 ∈ masses L by simp [hl])
  have hn : u ≠ v := fun h => by subst v; omega
  have h₀ (t : K) (ht : t ∈ L.roots.toFinset) : t ≠ 0 := by
    rintro rfl
    exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp ht))
  obtain ⟨l,b⟩ := cycle (h₀ _ hu)
  obtain ⟨m,c⟩ := cycle (h₀ _ hv')
  have hz (w : K) (hw : w ∈ l) : w ≠ 0 :=
    fun he => b.ne ((b.roots _ hw).symm.trans (by simp [he]))
  have h₃ (w : K) (hw : w ∈ l) : f.rootMultiplicity w = 5 := by
    rw [ho.order (hz _ hw),b.roots _ hw,h₁]
  have h₄ (w : K) (hw : w ∈ m) : f.rootMultiplicity w = 2 := by
    have he : w ≠ 0 := fun he => c.ne ((c.roots _ hw).symm.trans (by simp [he]))
    rw [ho.order he,c.roots _ hw,h₂]
  obtain ⟨w,hw,ht⟩ := hv.all_roots (r := 2) (m := 21) hp ha hf hd (by decide)
    (by decide) (by decide) (b.disjoint c hn) (by
      intro t hh
      rcases List.mem_append.mp hh with h|h
      · rw [h₃ _ h]; decide
      rw [h₄ _ h]; decide) (by
      rw [List.map_append,List.map_congr_left h₃,List.map_congr_left h₄,List.map_const',
        List.map_const',b.length,c.length]
      decide)
  have h₅ (t : K) (hh : t ∈ l) :
      Value (center t P) (center t (y K*Q)) 10 160 14 (w t) := by
    simpa only [h₃ _ hh] using ht t (List.mem_append_left _ hh)
  have h₆ (t : K) (hh : t ∈ m) : w t = 0 := by
    obtain ⟨B,R,hR,hB,he⟩ := ht t (List.mem_append_right _ hh)
    rw [h₄ _ hh] at hR hB he
    by_contra ha
    have := hR.power_weight (by decide) hB (by decide) (he.trans_ne ha)
      ((hs.multiple (y K)).centered t) (by decide)
    omega
  obtain ⟨z,hz'⟩ := List.exists_mem_of_length_pos (show 0 < l.length by rw [b.length]; decide)
  rw [List.map_append,List.sum_append,b.total_at cp (character cq) (b := 1) (by decide)
    (by decide) (by decide) (by decide) w h₅ hz',List.map_congr_left h₆,List.map_const',
    c.length,List.sum_replicate,smul_zero,add_zero] at hw
  have he := h₅ z hz'
  rw [(mul_eq_zero.mp hw).resolve_left (by norm_num)] at he
  exact five (hc z (h₃ _ hz')) (hz _ hz') he

end J2.TwentyOne
