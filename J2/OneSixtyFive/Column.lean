module

public import J2.OneSixtyFive.Moments.TwoActual
public import J2.OneSixtyFive.Moments.PairActual
public import J2.OneSixtyFive.Moments.MixedActual
public import J2.OneSixtyFive.Moments.SevenActual
public import J2.OneSixtyFive.Moments.CubicActual
public import J2.OneSixtyFive.Moments.QuarticActual
public import J2.GD.Jet.Profiles

/-! # The degree ten column at (110,165)

The six signed moments hold at all clock roots, including the roots with
mother multiplicity zero. If the top multiplicity occurs only once, the
leading moment is already nonzero. All other cases use the actual
normalized roots and the characteristic zero identities of the table.
-/

@[expose] public section
noncomputable section
namespace J2.OneSixtyFive
open GD Polynomial

variable {K : Type*} [Field K] {F : Polynomial K} {xs : List K}

def select (k : ℕ) : List K → List ℕ → List K
  | a::l, b::v => if b == k then a :: select k l v else select k l v
  | _,_ => []

theorem selected (F : Polynomial K) (k : ℕ) (xs : List K) :
    xs.filter (fun a => F.rootMultiplicity a == k) = select k xs (orders F xs) := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons,ih,show orders F (a::l) = F.rootMultiplicity a :: orders F l by rfl,select]

omit [Field K] in
theorem seven_entries (hl : xs.length + 1 = 8) :
    ∃ a b c d e f g, xs = [a,b,c,d,e,f,g] := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,_|⟨i,l⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at hl <;> try omega
  exact ⟨a,b,c,d,e,f,g,rfl⟩

theorem ten_profiles : ∀ l ∈ profiles 7 3 9, l ∈
    [[2,2,1,1,1,1,1], [2,2,2,1,1,1,0], [2,2,2,2,1,0,0],
     [3,3,3,0,0,0,0], [3,3,2,1,0,0,0], [3,3,1,1,1,0,0],
     [3,2,2,2,0,0,0], [3,2,2,1,1,0,0], [3,2,1,1,1,1,0], [3,1,1,1,1,1,1]] :=
  by decide +kernel

variable [CharZero K] [IsAlgClosed K]
  {P Q H R : Plane K} {z J : K} {k : ℕ}

theorem Ten.impossible (h : Ten P Q R F J) (h₀ : F.rootMultiplicity 0 = 1) : False := by
  obtain ⟨xs,hn⟩ := h.nodes h₀
  obtain ⟨a,b,c,d,e,f,g,rfl⟩ := seven_entries hn.length
  have hp := ten_profiles _ (hn.profile rfl (by rw [h₀,h.degree]) (h.order_le h₀))
  have ht := h.top_three h₀ hn
  rw [selected] at ht
  have hd (hl : ∀ i ∈ orders F [a,b,c,d,e,f,g], i ≤ 2) :
      Cancel F (select 2 [a,b,c,d,e,f,g] (orders F [a,b,c,d,e,f,g])) 2 3 := by
    rw [← selected]
    exact h.top_two h₀ hn (fun z hz => hl _ (List.mem_map_of_mem hz))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · exact Two.exclude hn hp
  · rw [hp] at hd
    exact Cubic.exclude hn hp (hd (by decide)) h₀
  · rw [hp] at hd
    exact Quartic.exclude hn hp (hd (by decide)) h₀
  · rw [hp] at ht
    exact Seven.exclude hn hp ht h₀
  · rw [hp] at ht
    exact Mixed.exclude hn hp ht h₀
  · rw [hp] at ht
    exact Pair.exclude hn hp ht h₀
  all_goals
    rw [hp] at ht
    exact Cancel.singleton (z := a) ht (by decide)

theorem exclude_ten (h : Branch P Q H z 55 2 3 45 10 5 1 5 4 k) : False := by
  obtain ⟨_,_,_,F,_,t,_,h₀⟩ := Poles.input h (γ := 6) rfl rfl
  apply Ten.impossible t
  have := h.col_zero
  omega

end J2.OneSixtyFive
