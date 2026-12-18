module

public import J2.Twelve375.Seventeen

/-! # Scaling the free shear by 17 before projective reduction -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

open Check

variable {K : Type*} [Field K] {σ : ℕ → K}

def plain := [outerAngle,innerAngle,amplitude,condition8,condition14,condition16]

def lifted (σ : ℕ → K) : ℕ → K :=
  fun i => if i = 2 then 17*value σ 449 else σ i

def back : Book := [(349,1,[(1,1)]),(2,1,[(449,17)])]

theorem lifted_value (σ : ℕ → K) {m : ℕ} (hm : m % 2 = 1) :
    value (lifted σ) m = value σ m := by
  unfold value
  congr 2
  apply List.map_congr_left
  intro i hi
  have hn : i ≠ 2 := by
    intro he
    subst i
    have hv := Nat.dvd_of_mem_primeFactorsList hi
    omega
  exact ite_eq_right hn

theorem lifted_eval (σ : ℕ → K) {p : Check.Sum} (hp : p.all (fun t => t.1 % 2 == 1)) :
    Check.eval (lifted σ) p = Check.eval σ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨i,a⟩ := t
    rw [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hp
    rw [Check.eval,Check.eval,lifted_value σ hp.1,ih hp.2]

theorem Start.reverseScale [CharZero K] (h : Start σ) : Holds (lifted σ) back := by
  have hw : value σ 349 = 1 := by
    rw [show (349:ℕ) = tag 3 2 3 by decide +kernel]; exact h.one
  simp only [Holds,Twelve375.back,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    eval_form,Check.eval,value_one,lifted_value σ (m := 349) (by decide),
    lifted_value σ (m := 449) (by decide),hw,value_prime (lifted σ) (m := 2) (by decide)]
  norm_num [lifted]

private theorem lift_exact :
    projective.map (substitute back 20 1) = plain.map (substitute [] 0 1) := by
  decide +kernel

private theorem odd_plain : plain.all (fun p => p.all (fun t => t.1 % 2 == 1)) := by
  decide +kernel

theorem Start.lift [CharZero K] (h : Start σ) : Zeroes (lifted σ) projective := by
  have he : Zeroes σ plain :=
    ((((((empty _).cons h.constraint16).cons h.constraint14).cons h.constraint8).cons
      h.scale).cons h.inner).cons h.outer
  intro f hf
  have ht := List.mem_map_of_mem (f := substitute back 20 1) hf
  rw [lift_exact] at ht
  obtain ⟨g,hg,hgf⟩ := List.mem_map.mp ht
  have hh := congrArg (Check.eval (lifted σ)) hgf
  rw [(Check.start _).substitute,h.reverseScale.substitute,lifted_eval σ
    (List.all_eq_true.mp odd_plain g hg),he g hg,Nat.cast_one,one_mul,one_mul] at hh
  exact hh.symm

def support := [349,523,107,109,103,2]
def weight (n : ℕ) := if n = 2 then 10 else 1

theorem degree_test : graded support weight 20 projective := by decide +kernel

end J2.Twelve375
