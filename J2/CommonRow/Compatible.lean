module

public import J2.CommonRow.Ramified
public import J2.Cluster.Unique
public import J2.Residue.Descend

/-! # Filtering splits by the common index and its equality case -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q U V H : Plane K}
    {f L : K[X]} {z : K} {r s D c n i k a b d e : ℕ}

/-- At equality every heavy child has the full source index and therefore
terminates. Below equality all orders obey the same divisibility law. -/
def compatible (r s D i : ℕ) (w : Choice) : Bool :=
  let j := i*w.d/D
  let t := (r+s)*w.d-w.e
  decide (D ∣ i*w.d ∧ j ≤ t) &&
    (w.zero::w.orders).all (fun l =>
      if j = t then decide (w.e*l ≤ w.d) || Sieve.gridEnd r s w.d w.e 0 1 l
      else decide (¬ w.d ∣ j ∧ w.d ∣ j*l))

theorem Index.compatible_split (hi : Index r s D ((r+s)*D-c) P Q f i)
    (hz : f.rootMultiplicity z = k) (path : Shifts r s c k (center z P) (center z Q) U V)
    (h : Chart U V r s D c k) (t : Tie U V r s k a b) (u : Cut r s D c k a b d e)
    (sp : Split U V H r s k a b) (hm : ∀ w : K, (col H).rootMultiplicity w ≠ k)
    (ho : Orbits (GD.unitLeading (col H)) L b ((col H).rootMultiplicity 0)) :
    compatible r s D i ⟨a,b,d,e,(col H).rootMultiplicity 0,masses L⟩ = true := by
  have hd := sp.degree t.bp
  have hn := sp.col_ne t.bp
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root (col H)
    (degree_ne_of_natDegree_ne (n := 0) (hd.trans_ne h.kp.ne'))
  obtain ⟨_,j,he,hj⟩ := hi.split hz path h t u sp ((rootMultiplicity_pos hn).mpr hw)
    (lt_of_le_of_ne ((order_le_degree _ _).trans_eq hd) (hm w))
  simp only [compatible,he,Nat.mul_div_cancel_left _ h.dp,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨dvd_mul_right _ _,hj.bound⟩,List.all_eq_true.mpr ?_⟩
  intro l hl
  obtain ⟨v,hv⟩ : ∃ v : K, (col H).rootMultiplicity v = l := by
    rcases List.mem_cons.mp hl with rfl|hl
    · exact ⟨0,rfl⟩
    obtain ⟨v,_,hv⟩ := Cluster.realize hn ho hl
    exact ⟨v,hv⟩
  split
  · rename_i hj'
    by_cases hu : e*l ≤ d
    · simp [hu]
    rw [hj'] at hj
    have ht := h.child t u sp v hv (by omega)
    have he' := hj.direct (z := v) ((GD.unit_order hn v).trans hv) ht
    simp [he']
  · rename_i hj'
    have ht := lt_of_le_of_ne hj.bound hj'
    have hu := hj.dvd ht v
    rw [GD.unit_order hn v,hv] at hu
    exact decide_eq_true ⟨hj.primitive ht,hu⟩

/-- The split list can be filtered before expanding the individual charts. -/
theorem Index.choices (hi : Index r s D ((r+s)*D-c) P Q f i)
    (hz : f.rootMultiplicity z = k) (hh : Chart (center z P) (center z Q) r s D c k)
    (hp : Parent (center z P) r D n) (ht : Sieve.gridEnd r s D c 0 1 k = false) :
    ∃ U V H : Plane K, ∃ a b d e : ℕ, ∃ L : K[X],
      Shifts r s c k (center z P) (center z Q) U V ∧ Chart U V r s D c k ∧
      Tie U V r s k a b ∧ Cut r s D c k a b d e ∧ Split U V H r s k a b ∧
      Orbits (GD.unitLeading (col H)) L b ((col H).rootMultiplicity 0) ∧
      (⟨a,b,d,e,(col H).rootMultiplicity 0,masses L⟩ : Choice) ∈
        (live r s D c n 0 1 k).filter (compatible r s D i) := by
  obtain ⟨U,V,a,b,d,e,path,h,t,u,he|⟨hl,H,sp,hm⟩⟩ := hh.resolve
  · exact absurd (h.gridEnd t u he (grid_one _) (grid_one _)) (by simp [ht])
  obtain ⟨L,ho,hs⟩ := Cluster.split h (transfer hp path.border_eq.1)
    (grid_one _) (grid_one _) t u hl sp hm
  exact ⟨_,_,_,_,_,_,_,_,path,h,t,u,sp,ho,List.mem_filter.mpr
    ⟨hs,hi.compatible_split hz path h t u sp hm ho⟩⟩

end J2.CommonRow
