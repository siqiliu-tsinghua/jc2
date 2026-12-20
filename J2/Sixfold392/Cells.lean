module

public import J2.Sixfold392.System

/-! # The two lists of allowed monomials -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

structure Cell where
  i : ℕ
  j : ℕ
  odd : Bool
  deriving DecidableEq, Repr

def cells6 : List Cell :=
  [⟨8,4,false⟩,⟨10,3,true⟩,⟨12,3,false⟩,⟨13,2,true⟩,⟨14,2,true⟩,
   ⟨16,1,true⟩,⟨16,2,false⟩,⟨17,1,true⟩,⟨18,1,true⟩,⟨19,0,true⟩,
   ⟨19,1,false⟩,⟨20,0,true⟩,⟨20,1,false⟩,⟨21,0,true⟩,⟨22,0,true⟩,
   ⟨23,0,false⟩,⟨24,0,false⟩]

def cells7 : List Cell :=
  [⟨8,5,false⟩,⟨10,4,true⟩,⟨12,4,false⟩,⟨13,3,true⟩,⟨14,3,true⟩,
   ⟨16,2,true⟩,⟨16,3,false⟩,⟨17,2,true⟩,⟨18,2,true⟩,⟨19,1,true⟩,
   ⟨19,2,false⟩,⟨20,1,true⟩,⟨20,2,false⟩,⟨21,1,true⟩,⟨22,1,true⟩,
   ⟨23,0,true⟩,⟨23,1,false⟩,⟨24,0,true⟩,⟨24,1,false⟩,⟨25,0,true⟩,
   ⟨26,0,true⟩,⟨27,0,false⟩,⟨28,0,false⟩]

def cells (e : ℕ) := if e = 6 then cells6 else cells7

def liftY (i : ℕ) (d : K) :=
  if i = 19 ∨ i = 23 then y K+C d*x K^3 else y K

def part (V : Plane K) (d : K) (s : Cell) :=
  if s.odd then liftY s.i d * V^s.j else V^s.j

def build (V : Plane K) (d : K) (f : Cell → K) (L : List Cell) :=
  (L.map fun s => x K^s.i*(C (f s)*part V d s)).sum

def Built (V : Plane K) (d : K) (e : ℕ) (P : Plane K) :=
  ∃ f : Cell → K, P = build V d f (cells e)

theorem build_zero : Built V d e 0 := by
  refine ⟨fun _ => 0,?_⟩
  unfold build
  induction cells e with
  | nil => simp
  | cons _ _ ih => simpa only [List.map_cons,List.sum_cons,map_zero,zero_mul,mul_zero,zero_add] using ih

private theorem build_add (L : List Cell) (f : Cell → K) (s : Cell) (z : K)
    (hn : L.Nodup) :
    build V d (fun k => if k = s then z+f k else f k) L =
      (if s ∈ L then x K^s.i*(C z*part V d s) else 0) + build V d f L := by
  induction L with
  | nil => simp [build]
  | cons k L ih =>
    obtain ⟨hk,hl⟩ := List.nodup_cons.mp hn
    simp only [build,List.map_cons,List.sum_cons,List.mem_cons] at ih ⊢
    rw [ih hl]
    by_cases he : k = s
    · subst k
      simp [hk]
      ring
    · simp [he,Ne.symm he]
      ring

theorem Built.add {s : Cell} (h : Built V d e P) (hs : s ∈ cells e) (z : K) :
    Built V d e (x K^s.i*(C z*part V d s)+P) := by
  obtain ⟨f,rfl⟩ := h
  have hn : (cells e).Nodup := by unfold cells; split <;> decide +kernel
  exact ⟨_,by rw [build_add _ f s z hn]; simp [hs]⟩

def small (e i : ℕ) := (19*e+18-5*i)/19
def large (e i : ℕ) := (19*e+18-6*i)/19

theorem allowed (he : e = 6 ∨ e = 7) (hi : 5 ≤ i)
    (hu : i + 2*(small e i+large e i+k) ≤ 4*e) :
    (small e i = large e i ∧ k = 0 ∧ ⟨i,small e i,false⟩ ∈ cells e) ∨
    (small e i = large e i+1 ∧ k ≤ 1 ∧ ⟨i,large e i,true⟩ ∈ cells e ∧
      (k ≠ 0 → ⟨i,small e i,false⟩ ∈ cells e)) := by
  have hb : ∀ e ∈ [6,7], ∀ i ∈ List.range 29, ∀ k ∈ List.range 15,
      5 ≤ i → i+2*(small e i+large e i+k) ≤ 4*e →
      (small e i = large e i ∧ k = 0 ∧ ⟨i,small e i,false⟩ ∈ cells e) ∨
      (small e i = large e i+1 ∧ k ≤ 1 ∧ ⟨i,large e i,true⟩ ∈ cells e ∧
        (k ≠ 0 → ⟨i,small e i,false⟩ ∈ cells e)) := by decide +kernel
  exact hb e (by simpa using he) i (List.mem_range.mpr (by omega))
    k (List.mem_range.mpr (by omega)) hi hu


end J2.Sixfold392
