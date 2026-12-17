module

public import J2.CommonRow.Compatible
public import J2.GD.Positive.Column
public import J2.Path.Crossing
public import J2.Cover.Full

/-! # Following a common index through arbitrary nested splits -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f L : K[X]} {z J : K}
    {r s D c n i k B u v M g : ℕ}

/-- A true split transports a single common index to *all* its
descendants. The depth is only a bound on how far we inspect the tree. -/
def admissible (r s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | depth+1, D, c, n, i, k =>
    Sieve.gridEnd r s D c 0 1 k ||
      (decide (i < (r+s)*D-c) && (live r s D c n 0 1 k).any fun w =>
        compatible r s D i w &&
          (w.zero :: w.orders).all fun l =>
            decide (w.e*l ≤ w.d) ||
              admissible r s depth w.d w.e w.index (i*w.d/D) l)

theorem Index.admissible (hi : Index r s D ((r+s)*D-c) P Q f i)
    (hz : f.rootMultiplicity z = k) (h : Chart (center z P) (center z Q) r s D c k)
    (hp : Parent (center z P) r D n) (depth : ℕ) :
    CommonRow.admissible r s depth D c n i k = true := by
  induction depth generalizing P Q f i z D c k n with
  | zero => rfl
  | succ depth ih =>
    rw [CommonRow.admissible,Bool.or_eq_true]
    obtain ⟨U,V,a,b,d,e,path,h',t,u,he|⟨hlt,A,sp,hm⟩⟩ := h.resolve
    · exact .inl (h'.gridEnd t u he (grid_one _) (grid_one _))
    obtain ⟨T,ho,hl⟩ := Cluster.split h' (transfer hp path.border_eq.1)
      (grid_one _) (grid_one _) t u hlt sp hm
    have hd := sp.degree t.bp
    have hn := sp.col_ne t.bp
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (col A)
      (degree_ne_of_natDegree_ne (n := 0) (hd.trans_ne h.kp.ne'))
    obtain ⟨h₁,j,h₂,hj⟩ := hi.split hz path h' t u sp ((rootMultiplicity_pos hn).mpr hx)
      (lt_of_le_of_ne ((order_le_degree _ _).trans_eq hd) (hm x))
    right
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true h₁,List.any_eq_true.mpr ⟨_,hl,?_⟩⟩
    rw [Bool.and_eq_true]
    refine ⟨hi.compatible_split hz path h' t u sp hm ho,?_⟩
    apply List.all_eq_true.mpr
    intro l hm'
    obtain ⟨y,hy⟩ : ∃ y : K, (col A).rootMultiplicity y = l := by
      rcases List.mem_cons.mp hm' with rfl|hm'
      · exact ⟨0,rfl⟩
      obtain ⟨y,_,hy⟩ := Cluster.realize hn ho hm'
      exact ⟨y,hy⟩
    dsimp only
    rw [h₂,Nat.mul_div_cancel_left _ h.dp,Bool.or_eq_true]
    rcases le_or_gt (e*l) d with he|he
    · exact .inl (decide_eq_true he)
    obtain ⟨α,_,hα,_,hA,_⟩ := sp.powers
    exact .inr (ih hj ((GD.unit_order hn y).trans hy) (h'.child t u sp y hy he)
      (of_orbits hn h.rp hα y (centerFace_border t.first hA y) ho))

/-- The same index has to work at the axis and at each orbit. -/
def candidates (depth r s D c : ℕ) (l : List ℕ) : List ℕ :=
  let n := (r+s)*D-c
  let m := GD.common D l
  (List.range (n+1)).filter fun i =>
    decide (0 < i ∧ (i = n ∨ (¬ D ∣ i ∧ D ∣ m*i))) &&
      l.all fun k => decide (c*k ≤ D) || admissible r s depth D c m i k

theorem Index.mem (hi : Index r s D ((r+s)*D-c) P Q f i)
    (h : Face r s D c B P Q f J) {l : List ℕ}
    (hl : ∀ k ∈ l, ∃ z : K, f.rootMultiplicity z = k) (depth : ℕ) :
    i ∈ candidates depth r s D c l := by
  have hb := hi.bound
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true ⟨hi.pos,?_⟩,List.all_eq_true.mpr ?_⟩
  · rcases hb.eq_or_lt with he|ht
    · exact .inl he
    refine .inr ⟨hi.primitive ht,GD.dvd_common (dvd_mul_right _ _) ?_⟩
    intro j hj
    obtain ⟨w,hw⟩ := hl j hj
    rw [mul_comm,← hw]
    exact hi.dvd ht w
  intro k hk
  obtain ⟨w,hw⟩ := hl k hk
  rw [Bool.or_eq_true]
  rcases le_or_gt (c*k) D with ha|ha
  · exact .inl (decide_eq_true ha)
  have hp := Cluster.index (D := D) h.monic.ne_zero (Nat.zero_lt_of_lt h.left) one_ne_zero w
    (P := center w P) (by rw [border_center,h.first,pow_comp,map_one,one_mul]) hl
  exact .inr (hi.admissible hw (h.chart hw ha) hp depth)

def survivors (depth r s M B u v D c k : ℕ) : List ℕ :=
  ((Sieve.Edge.mk M B u v D c k).corners r s).flatMap fun t =>
    candidates depth r s D c ((B-v*t.2.sum)::t.2)

theorem exists_index (h : Branch P Q H z g r s M B u v D c k) (depth : ℕ) :
    ∃ i ∈ survivors depth r s M B u v D c k, ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧
      Index r s D ((r+s)*D-c) (MvPolynomial.C α*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)
        (MvPolynomial.C β*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q) (GD.unitLeading (col H)) i := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have ht := h.column_positions ho
  obtain ⟨α,β,J,ha,hb,hf⟩ := Cover.face_coordinates h
  have hl : ∀ j ∈ ((B-v*(masses L).sum)::masses L),
      ∃ w : K, (GD.unitLeading (col H)).rootMultiplicity w = j := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [masses_total]; exact ⟨0,ht.order_zero⟩
    obtain ⟨w,_,hw⟩ := Cluster.realize h.col_ne ht hj
    exact ⟨w,(GD.unit_order h.col_ne w).trans hw⟩
  have hw : 0 < L.rootMultiplicity (z^u) := hz.symm ▸ h.edge.kp
  have hp := (masses_mem L).mpr ⟨_,(GD.root_mem ht.ne).mpr hw,hz⟩
  obtain ⟨w,hw₀,hw'⟩ := Cluster.realize h.col_ne ht hp
  have he := Cover.two_orders hf.monic.ne_zero hw₀
  have h₀ := (Cover.positive_zero h).1
  rw [hf.degree,GD.unit_order h.col_ne w,hw'] at he
  obtain ⟨i,hi⟩ := index hf (z := 0) h₀ (by have := h.edge.kp; omega)
  exact ⟨i,List.mem_flatMap.mpr ⟨_,h.corners ho hz,hi.mem hf hl depth⟩,α,β,ha,hb,hi⟩

theorem exclude (h : Branch P Q H z g r s M B u v D c k) (depth : ℕ)
    (he : survivors depth r s M B u v D c k = []) : False := by
  obtain ⟨_,hi,_⟩ := exists_index h depth
  exact List.not_mem_nil (he ▸ hi)

end J2.CommonRow
