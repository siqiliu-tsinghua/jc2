module

public import J2.Local.Slide

/-! # Transporting the defect through a horizontal layer

The auxiliary polynomial may acquire a large exterior degree. Keeping
its first column and the Jacobian bound together gives one divisibility
for every root of an outer face, independently of the number of
cancellations in the first column.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q V : Plane K} {w : Weight}
  {E F B L c : ℤ} {f g j : Polynomial K}

/-- A full column on the vertical axis, with at least two distinct roots. -/
structure AxisColumn (P : Plane K) (E : ℤ) (f : Polynomial K) : Prop where
  pos : 0 < E
  first : Layer 0 1 E P E f
  deg : (f.natDegree:ℤ) = E
  mixed : ∀ z : K, f.rootMultiplicity z ≠ f.natDegree

theorem AxisColumn.vertex (h : AxisColumn P E f) :
    idx 0 f.natDegree ∈ P.support :=
  (h.first.corner (by rw [Nat.cast_zero,zero_add,h.deg]) h.deg.symm rfl).1

theorem AxisColumn.degree_pos (h : AxisColumn P E f) : 0 < f.natDegree := by
  have := h.pos
  rw [← h.deg] at this
  exact_mod_cast this

variable [CharZero K] [IsAlgClosed K]

theorem Layer.other_degree (h : Layer 0 1 E P E f) (hp : 0 < E)
    (hd : 0 < f.natDegree) (hm : ∀ z : K, f.rootMultiplicity z ≠ f.natDegree)
    (hc : 0 < c)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hr : RowRel E (L-c) f j) : E*g.natDegree = B*f.natDegree := by
  have hf := h.ne (by decide)
  have hg := k.ne (by decide)
  have hj := l.ne (by decide)
  have ht := l.top.le (h.jac_bound k)
  rcases (show L ≤ E+B by omega).eq_or_lt with hL|hL
  · subst L
    have he := h.bracket k
    rw [add_zero,l.row,Int.cast_one,← map_one (Polynomial.C : K →+* Polynomial K)] at he
    obtain ⟨S,hS,hw⟩ := clock_of_stop hf hg hj hp hc one_ne_zero hr he
    have hhigh : 1 < S.natDegree := by
      by_contra! hle
      obtain ⟨z,hz⟩ := hw.linear_root hd hle
      exact hm z hz
    have hd' := congrArg Polynomial.natDegree hS
    rw [Polynomial.natDegree_mul hf hg,Polynomial.natDegree_mul hj hw.nonzero] at hd'
    have he₁ : (f.natDegree:ℤ)+g.natDegree = j.natDegree + (S.natDegree:ℤ) := by omega
    have he₂ := congrArg (Nat.cast : ℕ → ℤ) (hw.degree hd hhigh)
    rw [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg hc.le,Int.toNat_of_nonneg hp.le] at he₂
    linear_combination E*he₁ + hr.degrees hp hf hj hd - he₂
  · exact (h.rel k l (by omega)).degrees hp hf hg hd

theorem AxisColumn.other_degree (h : AxisColumn P E f) (hc : 0 < c)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hr : RowRel E (L-c) f j) : (g.natDegree:ℤ) = B := by
  have he := h.first.other_degree h.pos h.degree_pos h.mixed hc k l hr
  rw [h.deg,mul_comm B] at he
  exact mul_left_cancel₀ h.pos.ne' he

theorem AxisColumn.outer (h : AxisColumn P E f) (hc : 1 < c)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hr : RowRel E (L-c) f j)
    (hw : 0 < w 0) (ha : w 0 < w 1) (hp : Bound w P (E*w 1))
    (hj : Bound w (localJac E F P Q) ((E+F-L)*w 0+(L-c)*w 1)) :
    Bound w Q ((F-B)*w 0+B*w 1) ∧
    ∀ z : K, E ∣ B * ((faceCol w (E*w 1) P).rootMultiplicity z:ℤ) := by
  have hb := h.other_degree (by omega : 0 < c) k l hr
  have hi : ((F-B).toNat:ℤ) = F-B := by
    have := k.top.le (bound_horizontal Q)
    exact Int.toNat_of_nonneg (by omega)
  obtain ⟨hy,hmin⟩ := k.corner (i := (F-B).toNat) (by omega) hb.symm rfl
  have hle := l.top.le (h.first.jac_bound k)
  have hlt : (E+F-L)*w 0+(L-c)*w 1 < E*w 1+((F-B)*w 0+B*w 1)-w 1 := by
    have h₁ := mul_nonneg (by omega : 0 ≤ E+B-L) (sub_nonneg.mpr ha.le)
    have h₂ := mul_pos (sub_pos.mpr hc) (hw.trans ha)
    linear_combination h₁ + h₂
  have hp' := hp
  rw [← h.deg] at hp'
  have hd := hp'.faceCol_degree h.vertex hw (hw.trans ha)
  obtain ⟨hq,hs⟩ := transport_bound (D := 1) hw.ne' (by decide) (by simpa using ha)
    h.degree_pos h.vertex hp' hd hy hmin (by rw [one_mul,h.deg])
    (by rw [one_mul,hb,hi]; ring) hj (by rw [hi,hb,h.deg]; exact hlt)
  rw [hi,hb] at hq
  rw [hi,hb,h.deg] at hs
  have htp := top_of_mem hp h.vertex (by simp [wt_pair,h.deg])
  have htq := top_of_mem hq hy (by simp [wt_pair,hi,hb])
  rw [h.deg] at hd
  refine ⟨hq,fun z => ⟨(faceCol w ((F-B)*w 0+B*w 1) Q).rootMultiplicity z,?_⟩⟩
  exact (hs.orders h.pos (htp.faceCol_ne hw.ne') (htq.faceCol_ne hw.ne')
    (hd.symm ▸ h.degree_pos) z).symm

theorem AxisColumn.transfer (h : AxisColumn P E f) (hc : 1 < c)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hr : RowRel E (L-c) f j)
    (hw : 0 < w 0) (ha : w 0 < w 1) (hp : Bound w P (E*w 1))
    (hj : Bound w (localJac E F P Q) ((E+F-L)*w 0+(L-c)*w 1))
    (z : K) (hz : E ∣ (L-c) * ((faceCol w (E*w 1) P).rootMultiplicity z:ℤ)) :
    E ∣ c * ((faceCol w (E*w 1) P).rootMultiplicity z:ℤ) := by
  induction hn : (E+B-L).toNat using Nat.strong_induction_on generalizing Q F B g L j with
  | h n ih =>
    obtain ⟨hq,hd⟩ := h.outer hc k l hr hw ha hp hj
    have hle := l.top.le (h.first.jac_bound k)
    rcases (show L ≤ E+B by omega).eq_or_lt with heq|hlt
    · have ht := dvd_add (dvd_mul_right E ((faceCol w (E*w 1) P).rootMultiplicity z:ℤ)) (hd z)
      rw [← add_mul,← heq] at ht
      rw [sub_mul] at hz
      exact (dvd_sub_right ht).mp hz
    · rw [← sub_zero L] at hr
      obtain ⟨V,T,B',L',g',j',k',l',hr',hdrop,r,d,ht,hL,he⟩ :=
        local_improve h.first k l (by decide) h.pos h.degree_pos hr (by omega)
      rw [sub_zero] at hr'
      refine ih (E+B'-L').toNat (by omega) k' l' hr' ?_ ?_ rfl
      · rw [he]
        have hb := ((bound_x K w).pow (T-((r:ℤ)+1)*F).toNat).mul
          (((hq.pow r).mul hj).C_mul d)
        rw [Int.toNat_of_nonneg (sub_nonneg.mpr ht)] at hb
        convert hb using 1
        rw [hL]; ring
      · rw [hL,add_sub_assoc,add_mul,mul_assoc]
        exact dvd_add (dvd_mul_of_dvd_right (hd z) _) hz

/-- The numerical hypothesis is a Bézout condition on the three degrees.
It can be checked by integer arithmetic in concrete charts. -/
theorem AxisColumn.pure {m : ℕ} (h : AxisColumn P m f) (hc : 1 < c)
    (k : Layer 0 1 F Q F g) (l : Layer 0 1 (m+F) (localJac m F P Q) c j)
    (hr : RowRel m (c-c) f j)
    (hw : 0 < w 0) (ha : w 0 < w 1) (hp : Level w P m)
    (hj : Bound w (localJac m F P Q) ((m+F-c)*w 0+(c-c)*w 1))
    (hd : ∀ r : ℤ, (m:ℤ) ∣ F*r → (m:ℤ) ∣ c*r → (m:ℤ) ∣ r) :
    ∃ z : K, PureRow w P m z := by
  have hx : idx 0 m ∈ P.support := (Int.ofNat_inj.mp h.deg) ▸ h.vertex
  have hf := (top_of_mem hp hx (by simp [wt_pair])).faceCol_ne hw.ne'
  have hm := hp.faceCol_degree hx hw (hw.trans ha)
  have hm' : 0 < (faceCol w (m*w 1) P).natDegree := by
    rw [hm]
    exact_mod_cast h.pos
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (by
    rw [Polynomial.degree_eq_natDegree hf]
    simp [hm'.ne'])
  have hrp := (Polynomial.rootMultiplicity_pos hf).mpr hz
  have hF := (h.outer hc k l hr hw ha hp hj).2 z
  have hC := h.transfer hc k l hr hw ha hp hj z (by simp)
  have hdiv : m ∣ (faceCol w (m*w 1) P).rootMultiplicity z := by exact_mod_cast hd _ hF hC
  exact ⟨z,full_multiplicity hf hm (le_antisymm ((order_le_degree _ z).trans_eq hm)
    (Nat.le_of_dvd hrp hdiv))⟩

end J2
