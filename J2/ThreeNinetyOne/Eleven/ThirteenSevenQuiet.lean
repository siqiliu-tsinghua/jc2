module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenPoles

/-! # Reading lower weights with vanishing linear corrections -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed
namespace Seven

variable {γ : Mode} {ξ : Point K} {η : Point (ResidueField O)} {δ : K}
    {x : ℕ → ResidueField O} {r : Narrow.Layer layout}

def Quiet (γ : Mode) (q : Narrow.Layer layout) :=
  q.ref.mass < Narrow.radix ∧ ∀ m ∈ slots, weight m ≤ γ → 7 ∣ Narrow.digit q.ref (index m)

instance (γ : Mode) (q : Narrow.Layer layout) : Decidable (Quiet γ q) := by
  unfold Quiet
  infer_instance

def Reports (γ : Mode) (q : Narrow.Layer layout) (t : Terms) :=
  (∀ m ∈ t, weight m.1 = γ) ∧ Quiet γ (q - input t (lit 0))

instance (γ : Mode) (q : Narrow.Layer layout) (t : Terms) : Decidable (Reports γ q t) := by
  unfold Reports
  infer_instance

variable [CharP (ResidueField O) 7]

theorem quiet {fr : Frame γ O ξ d 1 (fun _ => 0)} (hr : Tracks fr r a)
    (hv : Quiet γ r) : Red O (d*a) 0 := by
  obtain ⟨_,b,⟨P,hf,hm,hb⟩,_,_,ha,he⟩ := hr
  have ht := hb.gathered fr.drop
  have hd : ∀ m ∈ slots, factor γ m ∣ Narrow.digit r.ref (index m) := by
    intro m hm
    unfold factor
    split
    · exact one_dvd _
    next hh => exact hv.2 m hm (not_lt.mp hh)
  obtain ⟨_,hc,hj⟩ := fr.all_pieces hf (hm.trans_lt hv.1) hd (List.Subset.refl slots)
  rw [← List.sum_toFinset _ (List.Nodup.of_map index unique)] at hj
  obtain ⟨_,_,_,hs⟩ := ha.add hc
  simp only [mul_zero,Finset.sum_const_zero] at hs
  have hz := (he.add hj).add ht
  rw [← hs,add_zero] at hz
  convert hz using 1
  unfold gather
  ring

theorem reported {fr : Frame γ O ξ (δ^γ) 1 (fun _ => 0)}
    (y : Control O ξ δ η) {t : Terms} (hr : Tracks fr r a)
    (hv : Reports γ r t) : Red O (δ^γ*a) (coeffs η t) := by
  have he := quiet (hr.sub (fixed fr (t':=t) rfl)) hv.2
  rw [mul_sub] at he
  simpa only [sub_add_cancel,zero_add] using he.add (y.homogeneous t hv.1)

def compact (i : ℕ) := input (reference i) (lit 0)

variable (y : Window O h p q d z a b A B D Z)
    (hs : Scaled O h (point h) a⁻¹ b⁻¹ δ x)

theorem Scaled.inner (hs : Scaled O h ξ a b δ x) (hi : γ < 21) :
    Frame γ O ξ (δ^γ) 1 (fun _ => 0) :=
  hs.control.frame (by decide) hi.le (hs.control.lower hs.seven hi)

include y hs in
omit [CharP (ResidueField O) 7] in
theorem compact_root [CharZero K] (hi : γ < 21)
    (fr : Frame γ O (point h) (δ^γ) 1 (fun _ => 0)) :
    Match (Tracks fr) 49 compact h.coeff := by
  intro i hj
  have hc : Red O (h.coeff i) (head (reference i)) := by
    rw [show head (reference i) = entry i from heads ⟨i,hj⟩]
    exact y.root i (by omega)
  by_cases hk : i = 6
  · subst i
    exact track fr hc (Packs.zero _ _) (hs.control.lower hs.sixth hi)
  by_cases hk' : 8 ≤ i
  · exact track fr hc (Packs.zero _ _) (hs.control.lower (hs.others i hk' hj) hi)
  exact fixed fr (anchored y.one y.first i (by omega))

def expression (ξ : Point K) (r : ℕ → K) : Plan → K
  | [] => 0
  | (i,t)::l => coeffs ξ t*r i+expression ξ r l

theorem express {fr : Frame γ O ξ d n x} {q : ℕ → Narrow.Layer layout} {v : ℕ → K} {pl : Plan}
    (hr : ∀ j ∈ pl, Tracks fr (q j.1) (v j.1)) :
    Tracks fr (combine q pl) (expression ξ v pl) := by
  induction pl with
  | nil => simpa only [combine,expression,Nat.cast_zero] using num fr 0
  | cons m l ih =>
    obtain ⟨i,t⟩ := m
    have he : Tracks fr (input t (lit 0)) (coeffs ξ t) := fixed fr rfl
    exact (he.mul (hr (i,t) (by simp))).add (ih (fun j hj => hr j (List.mem_cons_of_mem _ hj)))

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
