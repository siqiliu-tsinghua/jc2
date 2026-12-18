module

public import J2.Twenty345.P220K0
public import J2.Twenty345.P314K0
public import J2.Twenty345.P322K0
public import J2.Twenty345.P403K0
public import J2.Twenty345.P424K0
public import J2.Twenty345.P432K0
public import J2.Twenty345.SixFlat

/-! # Cases with three or four triples and a constant numerator -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 5]

structure Large (s : Finset ι) (m : ι → ℕ) : Prop where
  lower : 3 ≤ num s m 3
  upper : num s m 3 ≤ 4
  twice : num s m 2 < num s m 3
  light : num s m 1 ≤ 4
  rest : 2*num s m 2+num s m 1 ≤ 8
  mass : (∑ i ∈ s, m i) = 15 ∨ (∑ i ∈ s, m i) = 20

def Atom (s : Finset ι) (m : ι → ℕ) : Prop :=
  Shape s m 1 0 2 0 ∨ Shape s m 1 1 0 0 ∨ Shape s m 1 3 1 0 ∨ Shape s m 2 1 2 0

theorem Patch.no_six_sites (h : Patch s x m u) (hc : s.card = 6) (hu : IsUnit u) : False := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨_,r,hr,hv⟩ := h.unit_clock hu
  exact hr (hv.frobenius (p := 5) one_ne_zero hc)

theorem fits {n d l : ℕ} (h : ∀ i ∈ s, m i ≤ 3) (hg : num s m 0 = 0) :
    Shape s m n d l 0 ↔ num s m 3 = n ∧ num s m 2 = d ∧ num s m 1 = l :=
  ⟨fun hs => ⟨hs.triples,hs.doubles,hs.singles⟩,fun hs => ⟨h,hs.1,hs.2.1,hs.2.2,hg⟩⟩

set_option synthInstance.maxSize 512 in
theorem Patch.large_nonunit (h : Patch s x m u) (l : Law s x m B)
    (hb : B.natDegree = 0) (hs : Large s m) : ¬ IsUnit u := by
  intro hu
  have hg : num s m 0 = 0 := by
    by_contra! he
    exact low_five A (isUnit_of_dvd_unit (h.five_dvd (Nat.pos_of_ne_zero he)) hu)
  obtain ⟨b,c,hc⟩ := h.separated l hu (by have := hs.lower; omega)
  have he : (B.map (residue A)).natDegree = 0 := Nat.eq_zero_of_le_zero (natDegree_map_le.trans hb.le)
  have hd : Shape s m 3 1 4 0 ∨ Shape s m 3 2 2 0 ∨ Shape s m 4 0 3 0 ∨
      Shape s m 4 2 4 0 ∨ Shape s m 4 3 2 0 ∨ s.card = 6 := by
    simp only [fits h.upper hg]
    obtain ⟨hc',hh⟩ := counts h.upper
    obtain ⟨hn,hn',h₂,h₁,hr,ht⟩ := hs
    have hd : num s m 2 ≤ 3 := by omega
    rw [hc',hg]
    rw [hh] at ht
    have cases : ∀ (a : Fin 5) (b : Fin 4) (c : Fin 5),
        3 ≤ a.val → b.val < a.val → 2*b.val+c.val ≤ 8 →
        c.val+2*b.val+3*a.val = 15 ∨ c.val+2*b.val+3*a.val = 20 →
        (a.val = 3 ∧ b.val = 1 ∧ c.val = 4) ∨ (a.val = 3 ∧ b.val = 2 ∧ c.val = 2) ∨
        (a.val = 4 ∧ b.val = 0 ∧ c.val = 3) ∨ (a.val = 4 ∧ b.val = 2 ∧ c.val = 4) ∨
        (a.val = 4 ∧ b.val = 3 ∧ c.val = 2) ∨ 0+c.val+b.val+a.val = 6 := by decide +kernel
    exact cases ⟨_,Nat.lt_succ_of_le hn'⟩ ⟨_,Nat.lt_succ_of_le hd⟩ ⟨_,Nat.lt_succ_of_le h₁⟩
      hn h₂ hr ht
  rcases hd with hd|hd|hd|hd|hd|hd
  · obtain ⟨T,D,L,E,hq⟩ := hc.tile hd (by decide) (by decide)
    rw [he] at hq
    exact P314K0.impossible hq
  · obtain ⟨T,D,L,E,hq⟩ := hc.tile hd (by decide) (by decide)
    rw [he] at hq
    exact P322K0.impossible hq
  · obtain ⟨T,D,L,E,hq⟩ := hc.tile hd (by decide) (by decide)
    rw [he] at hq
    exact P403K0.impossible hq
  · obtain ⟨T,D,L,E,hq⟩ := hc.tile hd (by decide) (by decide)
    rw [he] at hq
    exact P424K0.impossible hq
  · obtain ⟨T,D,L,E,hq⟩ := hc.tile hd (by decide) (by decide)
    rw [he] at hq
    exact P432K0.impossible hq
  exact h.no_six_sites hd hu

theorem Patch.atom (h : Patch s x m u) (l : Law s x m B)
    (hb : B.natDegree = 0) (hu : ¬(5:A) ∣ u)
    (hg : num s m 0 = 0) (hp : 0 < num s m 3)
    (h₃ : num s m 3 ≤ 4) (h₂ : num s m 2 ≤ 3) (h₁ : num s m 1 ≤ 4)
    (hr : 2*num s m 2+num s m 1 ≤ 8) (hm : 5 ∣ ∑ i ∈ s, m i)
    (hn : ¬ Large s m) : Atom s m ∧ IsUnit u := by
  have hd : s.card ≤ 6 := by
    have := counts h.upper
    by_contra! he
    apply hn
    interval_cases hx : num s m 3 <;> constructor <;> omega
  have hv := h.small_unit hd hu
  refine ⟨?_,hv⟩
  have hh : Atom s m ∨ Shape s m 2 2 0 0 ∨ Shape s m 3 0 1 0 := by
    have he : s.card ≠ 6 := fun e => h.no_six_sites e hv
    obtain ⟨hc',hh⟩ := counts h.upper
    simp only [Atom,fits h.upper hg]
    rw [hh] at hm
    have h₅ : num s m 1 + num s m 2 + num s m 3 < 6 := by omega
    have cases : ∀ (a : Fin 5) (b : Fin 4) (c : Fin 5),
        0 < a.val → c.val+b.val+a.val < 6 → 5 ∣ c.val+2*b.val+3*a.val →
        ((a.val = 1 ∧ b.val = 0 ∧ c.val = 2) ∨ (a.val = 1 ∧ b.val = 1 ∧ c.val = 0) ∨
          (a.val = 1 ∧ b.val = 3 ∧ c.val = 1) ∨ (a.val = 2 ∧ b.val = 1 ∧ c.val = 2)) ∨
        (a.val = 2 ∧ b.val = 2 ∧ c.val = 0) ∨ (a.val = 3 ∧ b.val = 0 ∧ c.val = 1) := by
      decide +kernel
    exact cases ⟨_,Nat.lt_succ_of_le h₃⟩ ⟨_,Nat.lt_succ_of_le h₂⟩ ⟨_,Nat.lt_succ_of_le h₁⟩
      hp h₅ hm
  rcases hh with hh|hh|hh
  · exact hh
  · obtain ⟨b,c,hc⟩ := h.separated l hv (by omega)
    obtain ⟨T,D,L,E,hq⟩ := hc.tile hh (by decide) (by decide)
    rw [Nat.eq_zero_of_le_zero ((natDegree_map_le (p := B) (f := residue A)).trans hb.le)] at hq
    exact (P220K0.impossible hq).elim
  have := h.three_separate l hh hv (by omega)
  exact (not_le_of_gt (by rw [this,hb]; decide : B.natDegree < (B.map (residue A)).natDegree)
    natDegree_map_le).elim

end J2.Twenty345
