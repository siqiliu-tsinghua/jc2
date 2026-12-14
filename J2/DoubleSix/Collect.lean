module

public import J2.DoubleSix.Visible
public import J2.Residue.ConjugatePair
public import J2.ThreeCycle.Collect
public import J2.Cluster.Normalized
public import J2.Cluster.Tree
public import J2.Sixfold.Split
public import J2.Residue.Descend

/-! # Residues on two triple roots and on one cubic orbit -/

@[expose] public section
noncomputable section
namespace J2.DoubleSix
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}

open ThreeCycle Opposite

theorem pair (h : AtIndex P Q 12 N i v) (hv : i < N)
    (hn : a ≠ 0) (hp : border P = C a*f^2) (hm : f.Monic) (hd : f.natDegree = 6)
    (hz : z ≠ t) (h₁ : f.rootMultiplicity z = 3) (h₂ : f.rootMultiplicity t = 3) :
    ∃ x y, Value (center z P) (center z Q) 6 N i x ∧
      Value (center t P) (center t Q) 6 N i y ∧ x+y = v := by
  obtain ⟨w,hw,hh⟩ := h.all_roots (r := 2) (m := 6) hp hn hm hd (by decide) (by decide)
    hv (xs := [z,t]) (by simp [hz]) (by
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl <;> omega) (by simp [h₁,h₂])
  exact ⟨w z,w t,by simpa [h₁] using hh z (by simp),by simpa [h₂] using hh t (by simp),
    by simpa using hw⟩

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem one_cycle (h : AtIndex P Q 6 100 i v) (hv : i < 100)
    (hn : a ≠ 0) (hp : border P = C a*f^2) (hm : f.Monic) (hd : f.natDegree = 3)
    {u : K} {xs : List K} (ha : Cycle u xs) (hz : ∀ z ∈ xs, f.rootMultiplicity z = 1)
    (cp : Cover.Character j 3 0 P) (cq : Cover.Character j 3 0 Q)
    (hj : j*j ≡ 1 [MOD 3]) (hi : i ≡ j [MOD 3]) :
    ∃ z w, f.rootMultiplicity z = 1 ∧
      Value (center z P) (center z Q) 2 100 i w ∧ 3*w = v := by
  obtain ⟨w,hw,hh⟩ := h.all_roots (r := 2) (m := 3) hp hn hm hd (by decide)
    (by decide) hv ha.nodup (by intro z h; rw [hz _ h]; decide)
    (by rw [List.map_congr_left hz,List.map_const',ha.length]; decide)
  obtain ⟨z,hz'⟩ := List.exists_mem_of_length_pos (show 0 < xs.length by rw [ha.length]; decide)
  have h₁ (t : K) (ht : t ∈ xs) : Value (center t P) (center t Q) 2 100 i (w t) := by
    simpa only [hz _ ht] using hh t ht
  rw [ha.total_at cp cq hj (by simpa) (by decide) hv w h₁ hz'] at hw
  exact ⟨z,_,hz _ hz',h₁ _ hz',hw⟩

theorem simple_cycle {u : ℕ} {L : K[X]}
    (s : Split P Q H 2 3 3 u 3) (g : Tie P Q 2 3 3 u 3)
    (ho : Orbits (GD.unitLeading (col H)) L 3 0) (hl : masses L = [1])
    (h : AtIndex (focus u 3 (2*3) P) V 6 100 i v) (hi : i < 100)
    (hq : Cover.Character j 3 0 V) (hj : j*j ≡ 1 [MOD 3]) (hu : 3 ∣ u+j)
    (he : i ≡ j [MOD 3]) :
    ∃ z w, (col H).rootMultiplicity z = 1 ∧
      Value (center z (focus u 3 (2*3) P)) (center z V) 2 100 i w ∧ 3*w = v := by
  classical
  obtain ⟨a,ha,hr⟩ := (masses_mem L).mp (show 1 ∈ masses L by simp [hl])
  have hn : a ≠ 0 := by
    rintro rfl
    exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp ha))
  obtain ⟨xs,hx⟩ := cycle hn
  obtain ⟨hm,hd,⟨α,hα,hp⟩,_⟩ := s.normalized g
  have hz (z : K) (ht : z ∈ xs) : (GD.unitLeading (col H)).rootMultiplicity z = 1 := by
    have hh : z ≠ 0 := fun e => hn ((hx.roots _ ht).symm.trans (by simp [e]))
    rw [ho.order hh,hx.roots _ ht,hr]
  obtain ⟨z,w,hh,hw⟩ := one_cycle h hi hα hp hm hd hx hz
    (g.first.focus_character g.bp hu (by decide)) hq hj he
  rw [GD.unit_order (s.col_ne g.bp)] at hh
  exact ⟨z,w,hh,hw⟩

end J2.DoubleSix
