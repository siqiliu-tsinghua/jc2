module

public import J2.TwoFifty.Octuple
public import J2.Approx.Scale

/-! # Contact bounds at the fivefold center and the three light satellite roots -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f g : Polynomial K} {J z : K} {q n m l : ℕ}

omit [CharZero K] in
theorem OctupleFace.orders (o : OctupleFace P Q f J) (hg : g ≠ 0)
    (hs : ∀ z, f.rootMultiplicity z = 1 → l ≤ g.rootMultiplicity z) :
    g.rootMultiplicity 0+3*l ≤ g.natDegree := by
  classical
  have hn := o.face.monic.ne_zero
  have h₀ : (0:K) ∈ f.roots.toFinset := (GD.root_mem hn).mpr (by rw [o.zero]; decide)
  have hu (z : K) (hz : z ∈ f.roots.toFinset.erase 0) : f.rootMultiplicity z = 1 := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hz
    have := o.other z hne
    have := (GD.root_mem hn).mp hm
    omega
  have hc := GD.degree_sum f
  rw [← Finset.add_sum_erase _ _ h₀,o.zero,o.face.degree,Finset.sum_congr rfl hu,
    Finset.sum_const,smul_eq_mul,mul_one] at hc
  have hw : (∑ z ∈ f.roots.toFinset, g.rootMultiplicity z) ≤ g.natDegree := by
    rw [← GD.degree_sum g]
    have he := Finset.sum_subset (Finset.subset_union_right (s₁ := f.roots.toFinset)
      (s₂ := g.roots.toFinset)) (f := fun z => g.rootMultiplicity z)
      (by intro z _ hn; rw [GD.root_mem hg] at hn; omega)
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; omega)
  rw [← Finset.add_sum_erase _ _ h₀] at hw
  apply le_trans _ hw
  apply Nat.add_le_add_left
  rw [show 3 = (f.roots.toFinset.erase 0).card by omega,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun z hz => hs z (hu z hz)

theorem OctupleFace.satellite (o : OctupleFace P Q f J) (hz : f.rootMultiplicity z = 1)
    (n : ℕ) : ∃ U, PowerContact n P z 4 19 1 U := by
  have h := o.face
  have hp : Starts (center z P) 4 := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,hz])
  obtain ⟨U,path,hs,hb⟩ := GD.unit_until (E := 88) (F := 110) (c := 11) (L := 76)
    hp (by decide) (by decide) ((h.centered z).trans (mul_comm _ _)) (by simpa using h.jn)
      (by decide) (by decide +kernel)
  exact ⟨_,path.powerContact hs (weaken (v := 1) hb (by decide) (by decide))⟩

theorem OctupleFace.central (o : OctupleFace P Q f J) (n : ℕ) :
    ∃ U, PowerContact n P 0 20 17 4 U := by
  obtain ⟨U,V,path,g,t⟩ := (o.face.chart o.zero (by decide)).forced (a := 17) (b := 4)
    (by decide +kernel) (by decide) rfl
  exact ⟨U,path.powerContact g.first t.first⟩

theorem Octuple.size_four (o : Octuple P Q H) (h : PowerRow 4 (lower P) q g)
    (hq : q ≤ 34) : 21 ≤ g.natDegree ∧ (q ≤ 29 → 23 ≤ g.natDegree) ∧
      (q ≤ 25 → 24 ≤ g.natDegree) := by
  obtain ⟨a,_,_,ha,_,hf⟩ := o.scale
  have h' := h.scale (by decide) ha
  obtain ⟨U,hu⟩ := hf.central 4
  have hc := hu.order (m := 5) h' (by decide) (by decide) (by decide)
  have hs := hf.orders (l := 3) h'.nz (by
    intro z hz
    obtain ⟨V,hv⟩ := hf.satellite hz 4
    have := hv.order (m := 1) h' (by decide) (by decide) (by decide)
    omega)
  rw [natDegree_C_mul ha] at hs
  omega

theorem Octuple.size_two (o : Octuple P Q H) (h : PowerRow 2 (lower P) q g)
    (hq : q ≤ 51) : 14 ≤ g.natDegree ∧ (q ≤ 50 → 15 ≤ g.natDegree) ∧
      (q ≤ 46 → 16 ≤ g.natDegree) := by
  obtain ⟨a,_,_,ha,_,hf⟩ := o.scale
  have h' := h.scale (by decide) ha
  obtain ⟨U,hu⟩ := hf.central 2
  have hc := hu.order (m := 10) h' (by decide) (by decide) (by decide)
  have hs := hf.orders (l := 2) h'.nz (by
    intro z hz
    obtain ⟨V,hv⟩ := hf.satellite hz 2
    have := hv.order (m := 2) h' (by decide) (by decide) (by decide)
    omega)
  rw [natDegree_C_mul ha] at hs
  omega

end J2.TwoFifty
