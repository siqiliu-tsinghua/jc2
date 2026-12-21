module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualTable

/-! # Scaled differences of polynomial coefficient functions -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

def Close (O : ValuationSubring K) (d a b : K) :=
  ∃ A B, Red O a A ∧ Red O b B ∧ Red O (d*(a-b)) 0

theorem close_rules (O : ValuationSubring K) (d : K) : Rules (Close O d) := by
  constructor
  · exact fun i => ⟨_,_,Red.nat O i,Red.nat O i,by rw [sub_self,mul_zero];exact Red.zero O⟩
  · rintro a b c e ⟨_,_,ha,hc,hu⟩ ⟨_,_,hb,he,hv⟩
    refine ⟨_,_,ha.add hb,hc.add he,?_⟩
    convert hu.add hv using 1 <;> ring
  · rintro a b c e ⟨_,_,ha,hc,hu⟩ ⟨_,_,hb,he,hv⟩
    refine ⟨_,_,ha.sub hb,hc.sub he,?_⟩
    convert hu.sub hv using 1 <;> ring
  rintro a b c e ⟨_,_,ha,hc,hu⟩ ⟨_,_,hb,he,hv⟩
  refine ⟨_,_,ha.mul hb,hc.mul he,?_⟩
  convert (hu.mul hb).add (hc.mul hv) using 1 <;> ring

theorem Close.red (h : Close O d a b) : Red O (d*(a-b)) 0 := by
  obtain ⟨_,_,_,_,hr⟩ := h
  exact hr

theorem Close.fixed (ha : Red O a A) : Close O d a a :=
  ⟨_,_,ha,ha,by rw [sub_self,mul_zero];exact Red.zero O⟩

theorem Close.scale (h : Close O d a b) (hp : Red O p A) : Close O (d*p) a b := by
  obtain ⟨_,_,ha,hb,hr⟩ := h
  refine ⟨_,_,ha,hb,?_⟩
  convert hr.mul hp using 1 <;> ring

/-- Only the constant and the first difference are needed here. -/
structure Step where
  c : ℤ
  lin : Word

instance : NatCast Step := ⟨fun n => ⟨n,lit 0⟩⟩
instance : Add Step := ⟨fun a b => ⟨a.c+b.c,Check.Packed.plus a.lin b.lin⟩⟩
instance : Sub Step := ⟨fun a b =>
  ⟨a.c-b.c,Check.Packed.plus a.lin (scaleWord (-1) b.lin)⟩⟩
instance : Mul Step := ⟨fun a b =>
  ⟨a.c*b.c,Check.Packed.plus (scaleWord a.c b.lin) (scaleWord b.c a.lin)⟩⟩

def Delta (O : ValuationSubring K) (d : K) (n : ℕ) (x : ℕ → ResidueField O)
    (s : Step) (y : K × K) :=
  Red O y.1 s.c ∧ Red O y.2 s.c ∧ ∃ A, Packs n x s.lin A ∧ Red O (d*(y.1-y.2)) A

theorem delta_rules [CharP (ResidueField O) 7] (d : K) (n : ℕ) (x : ℕ → ResidueField O) :
    Rules (Delta O d n x) := by
  constructor
  · intro i
    have hi : Red O (i:K) ((i:ℤ):ResidueField O) := by simpa using Red.nat O i
    exact ⟨hi,hi,_,Packs.zero _ _,by change Red O (d*((i:K)-i)) 0; rw [sub_self,mul_zero]; exact Red.zero O⟩
  · rintro a b u v ⟨ha,ha',_,hs,hu⟩ ⟨hb,hb',_,ht,hv⟩
    refine ⟨?_,?_,_,hs.add ht,?_⟩
    · change Red O (u.1+v.1) ((a.c+b.c:ℤ):ResidueField O)
      rw [Int.cast_add]
      exact ha.add hb
    · change Red O (u.2+v.2) ((a.c+b.c:ℤ):ResidueField O)
      rw [Int.cast_add]
      exact ha'.add hb'
    simpa only [Prod.fst_add,Prod.snd_add,add_sub_add_comm,mul_add] using hu.add hv
  · rintro a b u v ⟨ha,ha',_,hs,hu⟩ ⟨hb,hb',_,ht,hv⟩
    refine ⟨?_,?_,_,hs.add (ht.scale (-1)),?_⟩
    · change Red O (u.1-v.1) ((a.c-b.c:ℤ):ResidueField O)
      rw [Int.cast_sub]
      exact ha.sub hb
    · change Red O (u.2-v.2) ((a.c-b.c:ℤ):ResidueField O)
      rw [Int.cast_sub]
      exact ha'.sub hb'
    simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_neg,Int.cast_one,neg_one_mul]
    convert hu.sub hv using 1 <;> ring
  rintro a b u v ⟨ha,ha',_,hs,hu⟩ ⟨hb,hb',_,ht,hv⟩
  refine ⟨?_,?_,_,(ht.scale a.c).add (hs.scale b.c),?_⟩
  · change Red O (u.1*v.1) ((a.c*b.c:ℤ):ResidueField O)
    rw [Int.cast_mul]
    exact ha.mul hb
  · change Red O (u.2*v.2) ((a.c*b.c:ℤ):ResidueField O)
    rw [Int.cast_mul]
    exact ha'.mul hb'
  simp only [Prod.fst_mul,Prod.snd_mul]
  convert (ha.mul hv).add (hb'.mul hu) using 1
  ring

theorem projection (g : K × K → K) (hg : g = Prod.fst ∨ g = Prod.snd) :
    Rules (fun u v => g u = v) := by
  rcases hg with rfl|rfl <;> constructor <;> intros <;> subst_vars <;> rfl

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
