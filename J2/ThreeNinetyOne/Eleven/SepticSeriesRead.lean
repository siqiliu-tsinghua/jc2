module

public import J2.ThreeNinetyOne.Eleven.SepticSeriesLayer

/-! # Verification of the scaled columns in a packed series -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed Check.LinearMod Check.Box
namespace Series
variable {ξ : Point K} {x : ℕ → ResidueField O} {fr : Frame O ξ d n x}
    {M : ℕ → ℕ} {r : Wide.Layer layout} {l : List Mon}

def piece (c : Code) (m : Mon) :=
  scaleWord ((Wide.digit c (index m) / factor m : ℕ):ℤ) (coord m)

def pieces (c : Code) : List Mon → Word
  | [] => lit 0
  | m::l => Check.Packed.plus (piece c m) (pieces c l)

def complete (r : Wide.Layer layout) := Check.Packed.plus r.lin (pieces r.ref slots)

def Valid (n : ℕ) (r : Wide.Layer layout) (w : ℕ) :=
  r.ref.mass < Wide.radix ∧ (∀ m ∈ slots, factor m ∣ Wide.digit r.ref (index m)) ∧
    Cut.Aligned n (complete r) w

instance (n : ℕ) (r : Wide.Layer layout) (w : ℕ) : Decidable (Valid n r w) := by
  unfold Valid
  infer_instance

variable [CharP (ResidueField O) 7]

theorem Frame.one_piece (fr : Frame O ξ d n x) {c : Code} {m : Mon}
    (hm : m ∈ slots) (hd : factor m ∣ Wide.digit c (index m)) :
    ∃ y, Packs n x (piece c m) y ∧ Red O (d*((Wide.digit c (index m):K)*ξ.value m)) y := by
  obtain ⟨_,ha,hb⟩ := fr.keep m hm
  let q := Wide.digit c (index m) / factor m
  have he : factor m * q = Wide.digit c (index m) := Nat.mul_div_cancel' hd
  refine ⟨_,ha.scale (q:ℤ),?_⟩
  rw [Int.cast_natCast,← he,Nat.cast_mul]
  convert (Red.nat O q).mul hb using 1
  ring

theorem Frame.all_pieces (fr : Frame O ξ d n x) {c : Code} {P : Polynomial ℕ}
    (hf : P.eval Wide.radix ≡ c.value [MOD layout.bank]) (hm : P.eval 1 < Wide.radix)
    (hd : ∀ m ∈ slots, factor m ∣ Wide.digit c (index m)) (hl : l ⊆ slots) :
    ∃ y, Packs n x (pieces c l) y ∧
      Red O (d*(l.map fun m => (P.coeff (index m):K)*ξ.value m).sum) y := by
  induction l with
  | nil => exact ⟨_,Packs.zero _ _,by simp; exact Red.zero O⟩
  | cons m l ih =>
    have h := hl (by simp : m ∈ m::l)
    obtain ⟨_,ha,hb⟩ := fr.one_piece h (hd m h)
    obtain ⟨_,hc,he⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
    rw [Wide.read_digit hf hm (inside m h)] at hb
    rw [pieces,List.map_cons,List.sum_cons,mul_add]
    exact ⟨_,ha.add hc,hb.add he⟩

theorem eval (hr : Tracks fr r a) (hv : Valid n r (M i)) :
    Red O (d*a) (action n (packed M) x i) := by
  obtain ⟨_,b,⟨P,hf,hm,hb⟩,_,_,ha,he⟩ := hr
  have ht := hb.gathered fr.drop
  obtain ⟨_,hc,hd⟩ := fr.all_pieces hf (hm.trans_lt hv.1) hv.2.1 (List.Subset.refl slots)
  rw [← List.sum_toFinset _ unique] at hd
  rw [Cut.read hv.2.2 (ha.add hc)]
  convert (he.add hd).add ht using 1
  · unfold gather
    ring
  rw [add_zero]

end Series

end Septic

end J2.ThreeNinetyOne.Eleven
