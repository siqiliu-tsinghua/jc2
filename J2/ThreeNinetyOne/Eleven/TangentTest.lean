module

public import J2.ThreeNinetyOne.Eleven.TangentLayer

/-! # Applying a checked left inverse to the error at the comparison scale -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.Packed Check.LinearMod

def Layer.finalRow (r : Layer) : Word :=
  Check.Packed.plus r.lin (scaleWord (r.c/7) (axis 0))

def Layer.checked (r : Layer) : Prop :=
  7 ∣ r.c ∧ 7 ∣ r.s ∧ 7 ∣ r.t ∧ 7 ∣ r.w ∧ r.finalRow.2 < base

instance (r : Layer) : Decidable r.checked := by unfold Layer.checked; infer_instance

def matrix (f : ℕ → Layer) : Table := fun i j => digit (f i).finalRow j

variable {x : ℕ → ResidueField O} {fr : Frame O p q d n x}

theorem Frame.axis (fr : Frame O p q d n x) (hi : i < n) (hz : x i = 0) :
    Tracks fr ⟨0,0,0,0,Tangent.axis i⟩ 0 :=
  ⟨by simpa using Red.zero O,_,Packs.axis x hi,by simpa [Layer.ref,hz] using Red.zero O⟩

theorem Frame.multiple (fr : Frame O p q d n x) {r : ℤ} (hr : 7 ∣ r) (ha : Red O a 0) :
    Red O (d*((r:K)*a)) 0 := by
  obtain ⟨v,rfl⟩ := hr
  have he := (fr.seven.mul (Red.int O v)).mul ha
  rw [mul_zero] at he
  rw [Int.cast_mul,Int.cast_ofNat]
  convert he using 1
  ring

theorem Frame.tail (fr : Frame O p q d n x) {r : Layer} (hr : r.checked) :
    Red O (d*r.ref p q) (((r.c/7:ℤ):ResidueField O)*x 0) := by
  have hu : Red O (d*(r.c:K)) (((r.c/7:ℤ):ResidueField O)*x 0) := by
    have hm := congrArg (Int.cast : ℤ → K) (Int.ediv_mul_cancel hr.1)
    rw [Int.cast_mul,Int.cast_ofNat] at hm
    convert (Red.int O (r.c/7)).mul fr.seven using 1
    rw [← hm]
    ring
  have hv := ((hu.add (fr.multiple hr.2.1 fr.ps)).add
    (fr.multiple hr.2.2.1 fr.qs)).add
    (fr.multiple hr.2.2.2.1 (by simpa using fr.qs.pow 2))
  simpa only [Layer.ref,mul_add,add_zero] using hv

variable [CharP (ResidueField O) 7]

theorem Tracks.vanish {r : Layer} (h : Tracks fr r 0) (hc : r.checked) :
    Packs n x r.finalRow 0 := by
  obtain ⟨_,y,hy,hr⟩ := h
  have hn := fr.enough
  have hv := hy.add ((Packs.axis x (by omega : 0 < n)).scale (r.c/7))
  have he := (hr.add (fr.tail hc)).of_eq_zero (by ring)
  rwa [he] at hv

theorem checked_kernel (f : ℕ → Layer) (h : ∀ i < n, Tracks fr (f i) 0)
    (hc : ∀ i : Fin n, (f i).checked) (a b : ℕ → ℕ)
    (he : ∀ i j : Fin n, (matrix f i j-packed b i j) % 7 = 0)
    (hinv : ∀ i j : Fin n, (product n (packed a) (packed b) i j-identity i j) % 7 = 0) :
    ∀ i < n, x i = 0 := by
  refine injective (p:=7) he hinv ?_
  intro i hi
  have hu := hc ⟨i,hi⟩
  have hv := ((h i hi).vanish hu).read hu.2.2.2.2
  simpa only [action,matrix,Int.cast_natCast] using hv

end Tangent

end J2.ThreeNinetyOne.Eleven
