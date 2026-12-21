module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualApply

/-! # First terms with unrestricted relative sizes of the inverse multipliers -/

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

variable {S T Q : ResidueField O} {m : Mon} {τ : Terms}

def unit : ℕ → Mon
  | 0 => (1,0,0,0,0,0,0)
  | 1 => (0,1,0,0,0,0,0)
  | 2 => (0,0,1,0,0,0,0)
  | 3 => (0,0,0,1,0,0,0)
  | 4 => (0,0,0,0,1,0,0)
  | 5 => (0,0,0,0,0,1,0)
  | _ => (0,0,0,0,0,0,1)

def front (m : Mon) := m.1+m.2.1+m.2.2.1+m.2.2.2.1+m.2.2.2.2.1

theorem split_front (hm : 0 < front m) : ∃ i < 5, ∃ r, m = unit i+r := by
  obtain ⟨s,t,a,b,c,i,j⟩ := m
  simp only [front] at hm
  cases s with
  | succ x => exact ⟨0,by decide,(x,t,a,b,c,i,j),by simp [unit,add_comm]⟩
  | zero =>
  cases t with
  | succ x => exact ⟨1,by decide,(0,x,a,b,c,i,j),by simp [unit,add_comm]⟩
  | zero =>
  cases a with
  | succ x => exact ⟨2,by decide,(0,0,x,b,c,i,j),by simp [unit,add_comm]⟩
  | zero =>
  cases b with
  | succ x => exact ⟨3,by decide,(0,0,0,x,c,i,j),by simp [unit,add_comm]⟩
  | zero =>
  cases c with
  | succ x => exact ⟨4,by decide,(0,0,0,0,x,i,j),by simp [unit,add_comm]⟩
  | zero => omega

theorem value_add (ξ : Point K) (m r : Mon) :
    ξ.value (m+r) = ξ.value m*ξ.value r := by
  simp only [Point.value,Prod.fst_add,Prod.snd_add,pow_add]
  ring

theorem level_add (m r : Mon) : level (m+r) = level m+level r := by
  simp only [level,Prod.fst_add,Prod.snd_add]
  omega

theorem level_zero (m : Mon) : level m = 0 ↔ m = 0 := by
  obtain ⟨s,t,a,b,c,i,j⟩ := m
  simp [level,and_assoc]

theorem red_zero (hs : ξ.Small O) (hm : 0 < level m) : Red O (ξ.value m) 0 := by
  simpa only [ite_eq_right (show index m ≠ 0 by unfold level at hm; unfold index; omega)]
    using origin hs m

structure First (O : ValuationSubring K) (ξ : Point K) (d : K) (S T A B Q : ResidueField O) : Prop where
  s : Red O (d*ξ.s) S
  t : Red O (d*ξ.t) T
  a : Red O (d*ξ.a) A
  b : Red O (d*ξ.b) B
  c : Red O (d*ξ.c) Q

theorem First.higher (y : First O ξ d S T A B Q) (hs : ξ.Small O)
    (hf : 0 < front m) (hm : 1 < level m) : Red O (d*ξ.value m) 0 := by
  obtain ⟨i,hi,r,rfl⟩ := split_front hf
  rw [level_add,show level (unit i) = 1 by interval_cases i <;> rfl] at hm
  rw [value_add,← mul_assoc]
  have h := red_zero (m:=r) hs (by omega)
  interval_cases i
  · simpa [unit,Point.value] using y.s.mul h
  · simpa [unit,Point.value] using y.t.mul h
  · simpa [unit,Point.value] using y.a.mul h
  · simpa [unit,Point.value] using y.b.mul h
  simpa [unit,Point.value] using y.c.mul h

def regular (τ : Terms) := ∀ p ∈ τ, p.1 = 0 ∨ 0 < front p.1

instance (τ : Terms) : Decidable (regular τ) := by unfold regular; infer_instance

def mark (i : ℕ) : Terms → ℤ
  | [] => 0
  | (m,k)::l => (if m = unit i then k else 0)+mark i l

def linearPart (τ : Terms) (s t a b c : K) :=
  mark 0 τ*s+mark 1 τ*t+mark 2 τ*a+mark 3 τ*b+mark 4 τ*c

theorem First.read (y : First O ξ d S T A B Q) (hs : ξ.Small O) (ht : regular τ) :
    Red O (d*(Seven.coeffs ξ τ-head τ)) (linearPart τ S T A B Q) := by
  induction τ with
  | nil =>
    simp [Seven.coeffs,head,linearPart,mark]
    exact Red.zero O
  | cons p l ih =>
    obtain ⟨m,k⟩ := p
    have hl := ih fun p hp => ht p (List.mem_cons_of_mem _ hp)
    have hh : m = 0 ∨ 0 < front m := ht (m,k) List.mem_cons_self
    have hv : Red O (d*(ξ.value m-(if index m = 0 then 1 else 0)))
        (linearPart [(m,1)] S T A B Q) := by
      rcases hh with rfl|hh
      · simpa [linearPart,mark,Point.value,index,unit] using Red.zero O
      have hm : index m ≠ 0 := by unfold index; unfold front at hh; omega
      rw [ite_eq_right hm,sub_zero]
      by_cases hm' : 1 < level m
      · have hx (i) (hi : i < 5) : m ≠ unit i := by
          rintro rfl
          interval_cases i <;> norm_num [unit,level] at hm'
        simpa [linearPart,mark,ite_eq_right (hx 0 (by decide)),ite_eq_right (hx 1 (by decide)),
          ite_eq_right (hx 2 (by decide)),ite_eq_right (hx 3 (by decide)),ite_eq_right (hx 4 (by decide))] using y.higher hs hh hm'
      obtain ⟨i,hi,r,rfl⟩ := split_front hh
      rw [level_add,show level (unit i) = 1 by interval_cases i <;> rfl] at hm'
      rw [(level_zero r).mp (by omega),add_zero]
      interval_cases i
      · simpa [unit,Point.value,linearPart,mark] using y.s
      · simpa [unit,Point.value,linearPart,mark] using y.t
      · simpa [unit,Point.value,linearPart,mark] using y.a
      · simpa [unit,Point.value,linearPart,mark] using y.b
      simpa [unit,Point.value,linearPart,mark] using y.c
    convert ((Red.nat O k).mul hv).add hl using 1
    · simp only [Seven.coeffs,head,Int.cast_add,Int.cast_natCast]
      split <;> ring
    have he (j : ℕ) : ((if m = unit j then k else 0 : ℕ) : ResidueField O) =
        k*((if m = unit j then 1 else 0 : ℕ) : ResidueField O) := by split <;> simp
    simp only [linearPart,mark,add_zero,Int.cast_add,Int.cast_natCast,he]
    ring

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
