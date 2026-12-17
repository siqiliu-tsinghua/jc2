module

public import J2.DoubleFive.Basis

/-! # Successive subtraction of the leading term in the two-window basis -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open MvPolynomial OneForty

variable {K : Type*} [Field K] {P Q R : Plane K} {a b d : K} {e i n : ℕ}

def indices (e : ℕ) : List (ℕ × ℕ) :=
  (List.range (4*e+1) ×ˢ List.range (2*e+1)).filter fun p =>
    decide (Slot e p.1 p.2)

abbrev slots (e : ℕ) := (indices e).toFinset

theorem mem_slots : (i,n) ∈ slots e ↔ Slot e i n := by
  rw [slots,List.mem_toFinset,indices,List.mem_filter,decide_eq_true_eq,List.mem_product,
    List.mem_range,List.mem_range]
  exact ⟨And.right,fun h => ⟨⟨by have := h.1; omega,by have := h.1; omega⟩,h⟩⟩

def expansion (e : ℕ) (a b d : K) (v : ℕ × ℕ → K) :=
  ∑ k ∈ slots e, C (v k)*term a b d e k.1 k.2

def Built (P : Plane K) (e : ℕ) (a b d : K) : Prop := ∃ v, P = expansion e a b d v

theorem built_zero : Built (0 : Plane K) e a b d :=
  ⟨fun _ => 0,by simp [expansion]⟩

theorem Slot.built (h : Slot e i n) (a b d c : K) : Built (C c*term a b d e i n) e a b d := by
  refine ⟨fun k => if k = (i,n) then c else 0,?_⟩
  rw [expansion,Finset.sum_eq_single_of_mem (i,n) (mem_slots.mpr h)]
  · simp
  · intro k _ hk; simp [hk]

theorem Built.add (h : Built P e a b d) (g : Built Q e a b d) : Built (P+Q) e a b d := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  exact ⟨v+w,by simp only [expansion,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]⟩

theorem Window.sub (h : Window P e 1 a b d) (g : Window Q e 1 a b d) (c : K) :
    Window (P-C c*Q) e 1 a b d := by
  refine ⟨h.high.sub (g.high.C_mul _),?_,?_⟩
  · rw [map_sub,map_mul,subst_C]
    exact h.light.sub (g.light.C_mul _)
  · rw [near,map_sub,map_mul,subst_C]
    exact h.heavy.sub (g.heavy.C_mul _)

open Polynomial (degree_sub_lt_left degree_C_mul degree_eq_natDegree leadingCoeff_mul leadingCoeff_C
  leadingCoeff_ne_zero natDegree_lt_natDegree)

theorem drop_term (hr : border R ≠ 0) (a b d : K) (e i : ℕ) :
    let N := (border R).natDegree
    let T := R-C (border R).leadingCoeff*core a b d e i N
    border T = 0 ∨ (border T).natDegree < N := by
  dsimp only
  obtain ⟨hm,hd⟩ := core_border a b d e i (border R).natDegree
  have ht := leadingCoeff_ne_zero.mpr hr
  rw [map_sub,map_mul,border_C]
  refine or_iff_not_imp_left.mpr fun hn => natDegree_lt_natDegree hn ?_
  apply degree_sub_lt_left _ hr
  · rw [leadingCoeff_mul,leadingCoeff_C,hm.leadingCoeff,mul_one]
  · rw [degree_C_mul ht,degree_eq_natDegree hr,degree_eq_natDegree hm.ne_zero,hd]

open Residue

theorem layer (he : e ≤ 6) (h : Window (x K^i*R) e 1 a b d) :
    ∃ S : Plane K, Built S e a b d ∧ x K^(i+1) ∣ x K^i*R-S ∧
      Window (x K^i*R-S) e 1 a b d := by
  suffices ∀ (k : ℕ) (T : Plane K), Window (x K^i*T) e 1 a b d →
      (border T = 0 ∨ (border T).natDegree < k) →
      ∃ S : Plane K, Built S e a b d ∧ x K^(i+1) ∣ x K^i*T-S ∧
        Window (x K^i*T-S) e 1 a b d from
    this ((border R).natDegree+1) R h (.inr (by omega))
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T ht hk
    by_cases hz : border T = 0
    · obtain ⟨W,rfl⟩ := x_dvd hz
      refine ⟨0,built_zero,?_,by rwa [sub_zero]⟩
      rw [sub_zero,pow_succ,← mul_assoc]
      exact dvd_mul_right _ _
    have hs := ht.slot hz
    let n := (border T).natDegree
    let A := C (border T).leadingCoeff*term a b d e i n
    have hu := ht.sub (hs.window a b d he) (border T).leadingCoeff
    have hp : x K^i*T - A = x K^i*(T-C (border T).leadingCoeff*core a b d e i n) := by
      unfold A term
      ring
    rw [hp] at hu
    obtain ⟨S,hw,hs',hw'⟩ := ih n (hk.resolve_left hz) _ hu (drop_term hz a b d e i)
    rw [← hp,sub_sub] at hs' hw'
    exact ⟨_,(hs.built a b d _).add hw,hs',hw'⟩

theorem Window.built (h : Window P e 1 a b d) (he : e ≤ 6) : Built P e a b d := by
  suffices ∀ k i : ℕ, 4*e < k+i → ∀ T, Window T e 1 a b d → x K^i ∣ T → Built T e a b d from
    this (4*e+1) 0 (by omega) P h (by simp)
  intro k
  induction k with
  | zero =>
    intro i hi T ht hd
    have hz : T = 0 := by
      ext m
      by_contra hm
      have hne : m ∈ T.support := mem_support_iff.mpr (by simpa using hm)
      have hw := ht.high _ hne
      rw [wt_dir] at hw
      have hl := x_dvd_entry hd (by omega : m 0 < i) (m 1)
      rw [entry,idx_eta] at hl
      exact mem_support_iff.mp hne hl
    rw [hz]; exact built_zero
  | succ k ih =>
    rintro i hi _ ht ⟨R,rfl⟩
    obtain ⟨S,hs,hu,hw⟩ := layer he ht
    simpa only [sub_add_cancel] using (ih (i+1) (by omega) _ hw hu).add hs

theorem expansion_first (e : ℕ) (a b d : K) (v : ℕ × ℕ → K) :
    entry (expansion e a b d v) 0 (2*e) = v (0,2*e) := by
  have h₀ : (0,2*e) ∈ slots e := mem_slots.mpr (by simp [Slot]; omega)
  rw [expansion,entry,coeff_sum,Finset.sum_eq_single_of_mem _ h₀]
  · obtain ⟨hm,hd⟩ := core_border a b d e 0 (2*e)
    change entry (C (v (0,2*e))*term a b d e 0 (2*e)) 0 (2*e) = _
    rw [entry_scale,term,pow_zero,one_mul,entry,← border_coeff,
      show (border (core a b d e 0 (2*e))).coeff (2*e) = 1 from
        by simpa only [hd] using hm.coeff_natDegree,mul_one]
  · rintro ⟨i,n⟩ hi hn
    have hh := mem_slots.mp hi
    have hv : 0 < i := by
      by_contra! hz
      obtain rfl : i = 0 := by omega
      unfold Slot at hh
      exact hn (Prod.ext rfl (by simp only; omega))
    change entry (C _*term _ _ _ _ i n) 0 (2*e) = _
    rw [entry_scale,term,entry_x_pow_mul hv,mul_zero]

end J2.DoubleFive
