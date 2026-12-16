module

public import J2.Octuple.Initial
public import J2.Eightfold.Full
public import J2.OneFifty.Endgame
public import J2.Path.Apply

/-! # Closing the two and three octuple configurations at degree 315 -/

@[expose] public section
noncomputable section
namespace J2.Octuple
open Polynomial Residue Poles Eightfold Minors Hankel

variable {K : Type*} [Field K] {P Q G D U : Plane K} {f g : K[X]}
    {j k l m n : ℕ} {J z w : K} {μ : ℕ → K} {u a b c v : K} {T : ℕ → Plane K} {p q r : ℕ}

variable [CharZero K] [IsAlgClosed K]

/-- A single shared square identity would require at least six simple
roots in addition to the three eightfold roots. -/
theorem exclude_box (g : Face 2 3 3 2 27 P Q f J) (s : Trio f z w u)
    (hu : Bound (axis 0) P 6) (hv : Bound (axis 0) Q 9) : False := by
  have hm : Many 27 (center z P) (center z Q) (f.comp (X+C z)) J := by
    refine ⟨g.translate z,?_,?_⟩
    · rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add]
      exact s.high z (by simp)
    intro t
    rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
    by_cases ht : t+z ∈ [z,w,u]
    · exact .inr (s.high _ ht)
    exact .inl (s.low _ ht)
  obtain ⟨H,M,hs⟩ := hm.square (center_bound hu z) (center_bound hv z)
  have hd := hs.degree
  rw [hm.degree] at hd
  have hlo := hs.lower (by omega)
  have hh (a : K) (ha : a ∈ [z,w,u]) : 0 < H.rootMultiplicity (a-z) := by
    have he := hs.order (a-z)
    rw [order_comp g.monic.ne_zero (by simp),eval_add,eval_X,eval_C,sub_add_cancel,
      s.high a ha] at he
    have := hs.orders (a-z)
    omega
  have hne := s.distinct
  simp at hne
  have h₁ := hh z (by simp)
  have h₂ := hh w (by simp)
  have h₃ := hh u (by simp)
  have := three_orders hs.heavy
    (show z-z ≠ w-z by simpa [eq_comm,sub_eq_zero] using hne.2.1.1)
    (show z-z ≠ u-z by simpa [eq_comm,sub_eq_zero] using hne.2.1.2)
    (show w-z ≠ u-z by simpa using hne.2.2)
  omega


theorem exclude_three (h : Poles.Data 2 3 3 2 27 4 P Q D f J) (s : Trio f z w u) : False := by
  obtain ⟨U,V,R,g,hu,hv⟩ := bounds h s
  exact exclude_box g.toFace s hu hv

omit [IsAlgClosed K] in
/-- Both horizontal configurations use the same two possibilities on this face. -/
theorem classify_by {L : K[X]} (hf : f ≠ 0)
    (ho : Orbits f L 1 k) (hz : f.rootMultiplicity 0 = 1)
    (hc : Opposite.masses L = [8,8,1,1,1,1,1,1,1,1,1,1] ∨
      Opposite.masses L = [8,8,8,1,1])
    (two : ∀ {z w}, z ≠ w → f.rootMultiplicity z = 8 → f.rootMultiplicity w = 8 →
      (∀ t, t ≠ z → t ≠ w → f.rootMultiplicity t ≤ 1) → False)
    (three : ∀ {z w u}, Trio f z w u → False) : False := by
  classical
  let S := L.roots.toFinset.filter fun t => L.rootMultiplicity t = 8
  have hm : S.card = 2 ∨ S.card = 3 := by
    rw [show S.card = ((Opposite.masses L).map fun n => if n = 8 then 1 else 0).sum by
      rw [Opposite.masses_sum,Finset.card_filter]]
    rcases hc with hc|hc <;> rw [hc] <;> decide
  have hd (t : K) (ht : t ∈ S) : t ≠ 0 ∧ f.rootMultiplicity t = 8 := by
    have h₈ := (Finset.mem_filter.mp ht).2
    have hn : t ≠ 0 := by
      rintro rfl
      rw [rootMultiplicity_eq_zero (show ¬ L.IsRoot 0 from ho.nz)] at h₈
      omega
    exact ⟨hn,by rw [ho.order hn,pow_one,h₈]⟩
  have hl (t : K) (ht : t ∉ S) : f.rootMultiplicity t ≤ 1 := by
    by_cases hn : t = 0
    · subst t; omega
    rw [ho.order hn,pow_one]
    by_contra! hh
    have hr := (GD.root_mem ho.ne).mpr (show 0 < L.rootMultiplicity t by omega)
    have hm := (Opposite.masses_mem L).mpr ⟨t,hr,rfl⟩
    apply ht
    refine Finset.mem_filter.mpr ⟨hr,?_⟩
    rcases hc with hc|hc <;> simp [hc] at hm <;> omega
  rcases hm with ht|ht
  · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp ht
    exact two hab (hd a (by simp [he])).2 (hd b (by simp [he])).2
      (fun t ha hb => hl t (by simp [he,ha,hb]))
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp ht
  have ha := (hd a (by simp [he])).1
  have hb := (hd b (by simp [he])).1
  have hc := (hd c (by simp [he])).1
  refine three (z := a) (w := b) (u := c) ⟨?_,?_,?_,?_⟩
  · exact (rootMultiplicity_pos hf).mp (by omega)
  · simp [hab,hac,hbc,Ne.symm ha,Ne.symm hb,Ne.symm hc]
  · exact fun t ht => (hd t (by simpa [he] using ht)).2
  exact fun t ht => hl t (by simpa [he] using ht)

theorem classify {L : K[X]} (h : Poles.Data 2 3 3 2 27 4 P Q D f J)
    (ho : Orbits f L 1 k) (hz : f.rootMultiplicity 0 = 1)
    (hc : Opposite.masses L = [8,8,1,1,1,1,1,1,1,1,1,1] ∨
      Opposite.masses L = [8,8,8,1,1]) : False := by
  exact classify_by h.monic.ne_zero ho hz hc (exclude h) (exclude_three h)

variable {H : Plane K}

theorem thirtyFifth (g : Routed P Q H z 2 3 78 27 78 27 3 1 3 2 8 ⟨78,3,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨_,_,_,_,d,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 78 27 3 1 3 2 8).corners 2 3 =
      [(0,[8,8,1,1,1,1,1,1,1,1,1,1]),(0,[8,8,8,1,1])] by decide +kernel,
    List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at hc
  obtain ⟨hp,hl⟩ := Cover.positive_zero h
  exact classify d (h.column_positions ho) (by omega) (hc.imp And.right And.right)

end J2.Octuple
