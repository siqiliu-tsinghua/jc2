module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenLayer
public import J2.ThreeNinetyOne.Eleven.SepticSeriesRead

/-! # Read a homogeneous component with its linear errors -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic Single Tangent Check.Packed Check.LinearMod Check.Box
namespace Seven
section Read
variable {γ : Mode} {ξ : Point K} {x : ℕ → ResidueField O} {fr : Frame γ O ξ d n x}
    {M : ℕ → ℕ} {r : Wide.Layer layout} {l : List Mon}

def piece (γ : Mode) (c : Code) (m : Mon) :=
  scaleWord ((Wide.digit c (index m) / factor γ m : ℕ):ℤ) (coord γ m)

def pieces (γ : Mode) (c : Code) : List Mon → Word
  | [] => lit 0
  | m::l => Check.Packed.plus (piece γ c m) (pieces γ c l)

def complete (γ : Mode) (r : Wide.Layer layout) := Check.Packed.plus r.lin (pieces γ r.ref slots)

def Valid (γ : Mode) (n : ℕ) (r : Wide.Layer layout) (w : ℕ) :=
  r.ref.mass < Wide.radix ∧ (∀ m ∈ slots, factor γ m ∣ Wide.digit r.ref (index m)) ∧
    Cut.Aligned n (complete γ r) w

instance (n : ℕ) (r : Wide.Layer layout) (w : ℕ) : Decidable (Valid γ n r w) := by
  unfold Valid
  infer_instance

variable [CharP (ResidueField O) 7]

theorem Frame.one_piece (fr : Frame γ O ξ d n x) {c : Code} {m : Mon}
    (hm : m ∈ slots) (hd : factor γ m ∣ Wide.digit c (index m)) :
    ∃ y, Packs n x (piece γ c m) y ∧ Red O (d*((Wide.digit c (index m):K)*ξ.value m)) y := by
  obtain ⟨_,ha,hb⟩ := fr.keep m hm
  let q := Wide.digit c (index m) / factor γ m
  have he : factor γ m * q = Wide.digit c (index m) := Nat.mul_div_cancel' hd
  refine ⟨_,ha.scale (q:ℤ),?_⟩
  rw [Int.cast_natCast,← he,Nat.cast_mul]
  convert (Red.nat O q).mul hb using 1
  ring

theorem Frame.all_pieces (fr : Frame γ O ξ d n x) {c : Code} {P : Polynomial ℕ}
    (hf : P.eval Wide.radix ≡ c.value [MOD layout.bank]) (hm : P.eval 1 < Wide.radix)
    (hd : ∀ m ∈ slots, factor γ m ∣ Wide.digit c (index m)) (hl : l ⊆ slots) :
    ∃ y, Packs n x (pieces γ c l) y ∧
      Red O (d*(l.map fun m => (P.coeff (index m):K)*ξ.value m).sum) y := by
  induction l with
  | nil => exact ⟨_,Packs.zero _ _,by simp; exact Red.zero O⟩
  | cons m l ih =>
    have h := hl (by simp : m ∈ m::l)
    obtain ⟨_,ha,hb⟩ := fr.one_piece h (hd m h)
    obtain ⟨_,hc,he⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
    rw [Wide.read_digit hf hm (inside h)] at hb
    rw [pieces,List.map_cons,List.sum_cons,mul_add]
    exact ⟨_,ha.add hc,hb.add he⟩

theorem eval (hr : Tracks fr r a) (hv : Valid γ n r (M i)) :
    Red O (d*a) (action n (packed M) x i) := by
  obtain ⟨_,b,⟨P,hf,hm,hb⟩,_,_,ha,he⟩ := hr
  have ht := hb.gathered fr.drop
  obtain ⟨_,hc,hd⟩ := fr.all_pieces hf (hm.trans_lt hv.1) hv.2.1 (List.Subset.refl slots)
  rw [← List.sum_toFinset _ (List.Nodup.of_map index unique)] at hd
  rw [Cut.read hv.2.2 (ha.add hc)]
  convert (he.add hd).add ht using 1
  · unfold gather
    ring
  rw [add_zero]


end Read

variable {γ : Mode}

abbrev Terms := List (Mon × ℕ)

def coeffs (ξ : Point K) : Terms → K
  | [] => 0
  | (m,i)::l => i*ξ.value m + coeffs ξ l

def head : Terms → ℤ
  | [] => 0
  | (m,i)::l => (if index m = 0 then i else 0) + head l

def codes : Terms → Code
  | [] => atom 0 0
  | (m,i)::l => Code.plus (atom m i) (codes l)

def input (t : Terms) (w : Word) : Wide.Layer layout := ⟨head t,codes t,w⟩

variable {ξ : Point K} {x : ℕ → ResidueField O} {t' : Terms} {w' : Word}
    (fr : Frame γ O ξ d n x)

theorem stored (ξ : Point K) (t : Terms) : Stores ξ (codes t) (coeffs ξ t) := by
  induction t with
  | nil => simpa only [codes,coeffs,Nat.cast_zero,zero_mul] using atom_ok ξ 0 0
  | cons a _ ih =>
    obtain ⟨m,i⟩ := a
    exact (atom_ok ξ m i).add ih

include fr

theorem point_zero (m : Mon) :
    Red O (ξ.value m) (if index m = 0 then 1 else 0) := by
  obtain ⟨a,b,c,d,e,g,h⟩ := m
  obtain ⟨hp,hq,hr,hs,hz,hg,hh⟩ := fr.small
  have he := ((((((hp.pow a).mul (hq.pow b)).mul (hr.pow c)).mul (hs.pow d)).mul (hz.pow e)).mul (hg.pow g)).mul (hh.pow h)
  split
  next ht =>
    simp only [index] at ht
    simpa only [Point.value,show a = 0 by omega,show b = 0 by omega,show c = 0 by omega,
      show d = 0 by omega,show e = 0 by omega,show g = 0 by omega,show h = 0 by omega,pow_zero,one_mul] using he
  next ht =>
    simp only [index] at ht
    have ha : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ g ≠ 0 ∨ h ≠ 0 := by omega
    rcases ha with ha|ha|ha|ha|ha|ha|ha <;> simpa only [Point.value,zero_pow ha,mul_zero,zero_mul] using he

theorem center (t : Terms) : Red O (coeffs ξ t) (head t) := by
  induction t with
  | nil => simpa [head,coeffs] using Red.zero O
  | cons a l ih =>
    obtain ⟨m,i⟩ := a
    simpa [coeffs,head,mul_ite] using ((Red.nat O i).mul (point_zero fr m)).add ih

theorem track (ha : Red O a (head t')) (hw : Packs n x w' A)
    (hr : Red O (d*(a-coeffs ξ t')) A) : Tracks fr (input t' w') a :=
  ⟨ha,_,stored _ _,center fr _,_,hw,hr⟩

theorem fixed (he : coeffs ξ t' = a) : Tracks fr (input t' (lit 0)) a := by
  subst a
  exact track fr (center fr _) (Packs.zero _ _) (by rw [sub_self,mul_zero]; exact Red.zero O)

theorem axis (hi : i < n) (he : x i = 0) :
    Tracks fr (input [] (Tangent.axis i)) 0 := by
  apply track fr _ (Packs.axis x hi)
  · simp only [coeffs,sub_zero,mul_zero,he]
    exact Red.zero O
  simpa [head] using Red.zero O

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
