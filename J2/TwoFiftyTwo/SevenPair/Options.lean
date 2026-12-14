module

public import J2.Residue.ChildDelay
public import J2.TwoForty.Triple.Away

/-! # The ten first splits of the other sevenfold root -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.SevenPair
open Polynomial Residue Cluster Opposite

variable {a b d e j i : ℕ}

theorem options {xs : List ℕ} (ht : (⟨a,b,d,e,j,xs⟩ : Choice) ∈ live 2 3 28 6 7 0 1 7) :
    3*b ≤ a ∧ a ≤ 4*b ∧ (30*b < 8*a ∨
      (a = 3 ∧ b = 1 ∧ d = 7 ∧ e = 3 ∧ ∀ m ∈ j::xs, m ≤ 2 ∨ m = 5) ∨
      (a = 7 ∧ b = 2 ∧ d = 7 ∧ e = 5 ∧ ∀ m ∈ j::xs, m ≤ 2) ∨
      (a = 26 ∧ b = 7 ∧ d = 14 ∧ e = 16 ∧ ∀ m ∈ j::xs, m ≤ 1)) := by
  have hh : (live 2 3 28 6 7 0 1 7).all (fun p =>
    decide (3*p.b ≤ p.a ∧ p.a ≤ 4*p.b) &&
    (decide (30*p.b < 8*p.a) ||
    (decide (p.a = 3 ∧ p.b = 1 ∧ p.d = 7 ∧ p.e = 3) &&
      (p.zero::p.orders).all (fun m => decide (m ≤ 2 ∨ m = 5))) ||
    (decide (p.a = 7 ∧ p.b = 2 ∧ p.d = 7 ∧ p.e = 5) && (p.zero::p.orders).all (· ≤ 2)) ||
    (decide (p.a = 26 ∧ p.b = 7 ∧ p.d = 14 ∧ p.e = 16) && (p.zero::p.orders).all (· ≤ 1)))) =
      true := by decide +kernel
  simpa only [Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc,
    or_assoc] using List.all_eq_true.mp hh _ ht

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {U V H G : Plane K} {v : K} {L : Polynomial K}

theorem delayed (g : Chart U V 2 3 28 6 7) (t : Tie U V 2 3 7 a b)
    (u : Cut 2 3 28 6 7 a b d e) (s : Split U V H 2 3 7 a b)
    (ho : Orbits (GD.unitLeading (col H)) L b ((col H).rootMultiplicity 0))
    (hl : (⟨a,b,d,e,(col H).rootMultiplicity 0,masses L⟩ : Choice) ∈ live 2 3 28 6 7 0 1 7)
    (hi : b*30 = i+a*8)
    (hv : AtIndex (focus a b 14 U) (G*focus a b 21 V) 14 128 i v) : v = 0 := by
  obtain ⟨_,_,hc⟩ := options hl
  refine g.after_split t u s hv ?_ ?_
  · rcases hc with h|⟨h,k,l,_⟩|⟨h,k,l,_⟩|⟨h,k,l,_⟩ <;> omega
  intro z m hm he
  subst m
  have hx := TwoForty.First.member (s.col_ne t.bp) ho z hm
  rcases hc with h|⟨rfl,rfl,rfl,rfl,cap⟩|⟨rfl,rfl,rfl,rfl,cap⟩|⟨rfl,rfl,rfl,rfl,cap⟩
  · omega
  · have : i = 6 := by omega
    subst i
    rcases cap _ hx with h | h
    · exact .inl ⟨by omega,by norm_num; omega⟩
    rw [h]
    exact .inr ⟨by decide,4,3,by decide +kernel,by decide,rfl,by decide,by decide⟩
  · have : i = 4 := by omega
    subst i
    have hh := cap _ hx
    rcases (show (col H).rootMultiplicity z = 1 ∨ (col H).rootMultiplicity z = 2 by omega)
      with h|h
    · rw [h]; exact .inl ⟨by decide,by decide⟩
    rw [h]
    exact .inr ⟨by decide,10,3,by decide +kernel,by decide,rfl,by decide,by decide⟩
  · have hh := cap _ hx
    rw [show (col H).rootMultiplicity z = 1 by omega,show i = 2 by omega]
    exact .inr ⟨by decide,27,2,by decide +kernel,by decide,rfl,by decide,by decide⟩

end J2.TwoFiftyTwo.SevenPair
