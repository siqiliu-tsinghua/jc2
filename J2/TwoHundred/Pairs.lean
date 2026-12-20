module

public import J2.TwoHundred.Normalized
public import J2.TwoHundred.Reduction
public import J2.Residue.Paired

/-! # The three paired orbits exclude the (2,6,2) boundary -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial Residue Opposite

variable {K : Type*} [Field K] [CharZero K] {a b c z : K}
  {P Q H : Plane K} {f : Polynomial K}

theorem six_distinct (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a^2 ≠ b^2) (hac : a^2 ≠ c^2) (hbc : b^2 ≠ c^2) :
    [a,-a,b,-b,c,-c].Nodup := by
  have h (x y : K) (hxy : x^2 ≠ y^2) : x ≠ y ∧ x ≠ -y ∧ -x ≠ y ∧ -x ≠ -y :=
    ⟨fun he => hxy (by rw [he]),fun he => hxy (by rw [he,neg_sq]),
     fun he => hxy (by rw [← he,neg_sq]),fun he => hxy (by rw [neg_inj.mp he])⟩
  have ha' : a ≠ -a := (neg_ne_self.mpr ha).symm
  have hb' : b ≠ -b := (neg_ne_self.mpr hb).symm
  have hc' : c ≠ -c := (neg_ne_self.mpr hc).symm
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true]
  have := h a b hab
  have := h a c hac
  have := h b c hbc
  tauto

variable [IsAlgClosed K]

theorem Pairs.reps (h : Pairs f) :
    ∃ a b c : K, a^2 ≠ b^2 ∧ a^2 ≠ c^2 ∧ b^2 ≠ c^2 ∧ [a,-a,b,-b,c,-c].Nodup ∧
      f.rootMultiplicity a = 1 ∧ f.rootMultiplicity (-a) = 1 ∧
      f.rootMultiplicity b = 1 ∧ f.rootMultiplicity (-b) = 1 ∧
      f.rootMultiplicity c = 1 ∧ f.rootMultiplicity (-c) = 1 := by
  classical
  obtain ⟨L,ho,hl⟩ := h
  have hn : L.roots.toFinset.card = 3 := by
    simpa [masses] using (show (masses L).length = 3 by rw [hl]; rfl)
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := Finset.card_eq_three.mp hn
  have make (x : K) (hx : x ∈ L.roots.toFinset) :
      ∃ a : K, a^2 = x ∧ a ≠ 0 ∧ f.rootMultiplicity a = 1 ∧ f.rootMultiplicity (-a) = 1 := by
    have hu : x ≠ 0 := by
      rintro rfl
      exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hx))
    have hv := (masses_mem L).mpr ⟨x,hx,rfl⟩
    simp [hl] at hv
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
    have ha' : a ≠ 0 := by rintro rfl; simp [← ha] at hu
    exact ⟨a,ha,ha',by rw [ho.order ha',ha,hv],
      by rw [ho.order (neg_ne_zero.mpr ha'),neg_sq,ha,hv]⟩
  obtain ⟨a,rfl,ha,ha₁,ha₂⟩ := make x (by simp [he])
  obtain ⟨b,rfl,hb,hb₁,hb₂⟩ := make y (by simp [he])
  obtain ⟨c,rfl,hc,hc₁,hc₂⟩ := make z (by simp [he])
  exact ⟨a,b,c,hxy,hxz,hyz,six_distinct ha hb hc hxy hxz hyz,ha₁,ha₂,hb₁,hb₂,hc₁,hc₂⟩

theorem Pairs.no_sum_at {r i N : ℕ} {α d t : K}
    (h : Pairs f) (hm : f.Monic) (hf : f.natDegree = 6)
    (hα : α ≠ 0) (hb : border P = C α*f^r) (hr : 0 < r)
    (hp : mirror P = P) (hq : mirror Q = Q)
    (he : AtIndex P Q (r*6) N i 0) (hn : Even N) (hi : i < N) (ht' : Odd i)
    (hd : d ≠ 0) (ht : t ≠ 0)
    (hc : ∀ z v : K, f.rootMultiplicity z = 1 → Value (center z P) (center z Q) r N i v →
      Cubic.p (z^2/d) = 0 ∧ v^3 = t*Cubic.q (z^2/d)) : False := by
  obtain ⟨a,b,c,hab,hac,hbc,hnd,ha₁,ha₂,hb₁,hb₂,hc₁,hc₂⟩ := h.reps
  obtain ⟨v,hs,hv⟩ := he.all_roots hb hα hm hf hr (by decide) hi hnd
    (by
      intro z hz
      simp at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
    (by simp [ha₁,ha₂,hb₁,hb₂,hc₁,hc₂])
  have pair (z : K) (hz : f.rootMultiplicity z = 1) (hz' : f.rootMultiplicity (-z) = 1)
      (hm : z ∈ [a,-a,b,-b,c,-c]) (hm' : -z ∈ [a,-a,b,-b,c,-c]) :
      Cubic.p (z^2/d) = 0 ∧ v z^3 = t*Cubic.q (z^2/d) ∧ v z = v (-z) := by
    have ha := hv z hm
    have hb := hv (-z) hm'
    rw [hz,mul_one] at ha
    rw [hz',mul_one] at hb
    exact ⟨(hc z _ hz ha).1,(hc z _ hz ha).2,ha.paired hb hp hq hr hn hi ht'⟩
  obtain ⟨ha,ha',ea⟩ := pair a ha₁ ha₂ (by simp) (by simp)
  obtain ⟨hb,hb',eb⟩ := pair b hb₁ hb₂ (by simp) (by simp)
  obtain ⟨hc,hc',ec⟩ := pair c hc₁ hc₂ (by simp) (by simp)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,← ea,← eb,← ec] at hs
  have inj {x y : K} (h : x ≠ y) : x/d ≠ y/d := mt (div_left_inj' hd).mp h
  exact Cubic.no_sum ha hb hc (inj hab) (inj hac) (inj hbc) ht
    ha' hb' hc' (by linear_combination hs/2)

theorem Pairs.no_sum {r : ℕ} {α d t : K}
    (h : Pairs f) (hm : f.Monic) (hf : f.natDegree = 6)
    (hα : α ≠ 0) (hb : border P = C α*f^r) (hr : 0 < r)
    (hp : mirror P = P) (hq : mirror Q = Q)
    (he : AtIndex P Q (r*6) 160 3 0) (hd : d ≠ 0) (ht : t ≠ 0)
    (hc : ∀ z v : K, f.rootMultiplicity z = 1 → Value (center z P) (center z Q) r 160 3 v →
      Cubic.p (z^2/d) = 0 ∧ v^3 = t*Cubic.q (z^2/d)) : False :=
  h.no_sum_at hm hf hα hb hr hp hq he (by decide) (by decide) (by decide) hd ht hc

theorem Stage.no_pairs (s : Stage P Q f) (h : Pairs f)
    (he : AtIndex (child P) (upper Q) (3*6) 160 3 0) : False := by
  obtain ⟨d,t,hd,ht,hc⟩ := s.common h
  obtain ⟨α,hα,hf⟩ := s.first
  exact h.no_sum s.monic s.degree hα hf (by decide)
    (mirror_even s.tie.first (by decide) (by decide) (by decide))
    (mirror_even s.tie.second (by decide) (by decide) (by decide)) he hd ht hc

theorem exclude_six (h : Branch P Q H z 50 3 4 40 10 5 1 10 4 6) : False := by
  obtain ⟨_,_,_,s,hp,he⟩ := to_pairs h
  exact s.no_pairs hp he

end J2.TwoHundred
