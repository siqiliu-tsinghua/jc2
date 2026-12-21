module

public import J2.ThreeNinetyOne.Eleven.SingleLayer

/-! # Input lists and extraction of scaled linear rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.Box
namespace Wide

variable {σ : ℕ → K} {x : ℕ → ResidueField O} {gs : List (ℕ × ℕ)}

open Check.Packed Tangent

variable {L : Layout} {fr : Scale O σ d n x gs}


/-- A term records four exponents followed by a natural coefficient. -/
abbrev Terms := List (ℕ × ℕ × ℕ × ℕ × ℕ)

def named (t : Terms) : Check.Sum :=
  t.map fun (i,j,k,l,m) => (key i j k l,(m:ℤ))

def bundle (L : Layout) : Terms → Code
  | [] => atom L 0 0 0 0 0
  | (i,j,k,l,m)::t => Code.plus (atom L i j k l m) (bundle L t)

theorem bundle_ok (L : Layout) (σ : ℕ → K) (t : Terms) :
    Encodes L σ (bundle L t) (Check.eval σ (named t)) := by
  induction t with
  | nil =>
    simpa only [bundle,named,List.map_nil,Check.eval,Nat.cast_zero] using constant L σ 0
  | cons w t ih =>
    obtain ⟨i,j,k,l,m⟩ := w
    rw [bundle,named,List.map_cons,Check.eval,Int.cast_natCast]
    exact (atom_ok L σ i j k l m).add ih

def input (L : Layout) (c : ℤ) (t : Terms) (w : Word) : Layer L :=
  ⟨c,bundle L t,w⟩

theorem track (fr : Scale O σ d n x gs) {c : ℤ} {t : Terms}
    (ha : Red O a c) (hc : origin (named t) = c) (hi : i < n)
    (hr : Red O (d*(a-Check.eval σ (named t))) (x i)) :
    Tracks fr (input L c t (Tangent.axis i)) a := by
  refine ⟨ha,_,bundle_ok _ _ _,?_,_,Packs.axis x hi,hr⟩
  show Red O _ c
  rw [← hc]
  exact red_origin fr.small _

theorem axis (fr : Scale O σ d n x gs) (hi : i < n) (he : x i = 0) :
    Tracks fr (input L 0 [] (Tangent.axis i)) 0 := by
  apply track (t:=[]) (c:=0) (a:=(0:K)) fr (by simp;exact Red.zero O) rfl hi
  simpa only [named,List.map_nil,Check.eval,sub_zero,mul_zero,he] using Red.zero O

theorem exact_input (fr : Scale O σ d n x gs) {c : ℤ} {t : Terms}
    (hc : origin (named t) = c) (ha : Check.eval σ (named t) = a) :
    Tracks fr (input L c t (lit 0)) a := by
  have hr := red_origin fr.small (named t)
  rw [hc] at hr
  exact ⟨ha ▸ hr,_,bundle_ok _ _ _,hr,_,Packs.zero _ _,by
    rw [ha,sub_self,mul_zero];exact Red.zero O⟩

variable {r : Layer L} {l : List ℕ}

def Layer.unpack (l : List ℕ) (r : Layer L) : Expansion := ⟨r.c,read L r.ref l,r.lin⟩

def Layer.checked (gs : List (ℕ × ℕ)) (l : List ℕ) (r : Layer L) : Prop :=
  Fits r.ref.deg L.size ∧ r.ref.mass < radix ∧ (r.unpack l).checked gs

instance (gs : List (ℕ × ℕ)) (l : List ℕ) (r : Layer L) : Decidable (r.checked gs l) := by
  unfold Layer.checked
  infer_instance

variable [CharP (ResidueField O) 7]

theorem Tracks.vanish (h : Tracks fr r 0) (hw : Window O σ d L l) (hc : r.checked gs l) :
    Packs n x ((r.unpack l).finalRow gs) 0 := by
  obtain ⟨_,a,ha,_,y,hy,hr⟩ := h
  have hd := ha.select hw hc.1 hc.2.1
  have hg : readTerms gs (r.unpack l).ref =
      some ((readTerms gs (r.unpack l).ref).getD (lit 0)) := by
    have hv := hc.2.2.1
    cases ht : readTerms gs (r.unpack l).ref <;> simp [ht] at hv ⊢
  obtain ⟨_,hb,ht⟩ := fr.terms hg
  have hv := hy.add hb
  have he := ((hr.add ht).add hd).of_eq_zero (by simp only [Layer.unpack];ring)
  rw [add_zero] at he
  rwa [he] at hv

open Check.LinearMod

theorem checked_kernel (f : ℕ → Layer L) (h : ∀ i < n, Tracks fr (f i) 0)
    (hw : Window O σ d L l) (hc : ∀ i : Fin n, (f i).checked gs l) (a b : ℕ → ℕ)
    (he : ∀ i j : Fin n, (matrix gs (fun k => (f k).unpack l) i j-packed b i j) % 7 = 0)
    (hinv : ∀ i j : Fin n, (product n (packed a) (packed b) i j-identity i j) % 7 = 0) :
    ∀ i < n, x i = 0 := by
  refine injective (p:=7) he hinv ?_
  intro i hi
  have hu := hc ⟨i,hi⟩
  have hv := ((h i hi).vanish hw hu).read hu.2.2.2
  simpa only [action,matrix,Int.cast_natCast] using hv

end Wide

end Single

end J2.ThreeNinetyOne.Eleven
