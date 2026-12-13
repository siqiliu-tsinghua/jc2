module

public import J2.TwoTwenty.Corner

/-! # Transporting the finite equations along ring maps -/

@[expose] public section
namespace J2.TwoTwenty

variable {R S : Type*} [CommRing R] [CommRing S] {n v : R}
  {p : Coords R} {k h : ℕ → R}

def Coords.map (φ : R →+* S) (p : Coords R) : Coords S :=
  ⟨φ p.m,φ p.u,φ p.y,φ p.c,φ p.l,φ p.A,φ p.w⟩

theorem fourth_map (φ : R →+* S) :
    fourthForm (φ n) (φ v) (φ ∘ k) (p.map φ) = φ (fourthForm n v k p) := by
  simp only [fourthForm,squared,entry1,entry2,entry3,entry4,Function.comp_apply,Coords.map,
    map_add,map_sub,map_mul,map_pow,map_ofNat,map_one]

theorem start_map (φ : R →+* S) (i : R) :
    start (φ n) (p.map φ) (φ i) = φ (start n p i) := by
  simp only [start,headTerm,Coords.map,map_mul,map_add,map_sub,map_one,map_ofNat]

theorem middle_map (φ : R →+* S) (i : R) :
    middle (φ n) (φ v) (p.map φ) (φ i) = φ (middle n v p i) := by
  simp only [middle,midTerm,Coords.map,map_mul,map_add,map_sub,map_one,map_ofNat]

theorem row_map (φ : R →+* S) (i : ℕ) :
    row (φ n) (φ v) (φ ∘ k) (φ ∘ h) (p.map φ) i = φ (row n v k h p i) := by
  simp only [row,Coords.map,Function.comp_apply,start,headTerm,middle,midTerm,finish,endTerm,
    gapTerm,resonance,map_add,map_sub,map_mul,map_one,map_ofNat,map_natCast,map_sum]

theorem System.map (hw : System n v k h p) (φ : R →+* S) :
    System (φ n) (φ v) (φ ∘ k) (φ ∘ h) (p.map φ) := by
  refine ⟨by simp [hw.unit],?_,by rw [fourth_map,hw.fourth,map_zero],?_,?_,?_⟩
  · change φ p.m*φ p.y=(φ p.u)^2
    rw [← map_mul,hw.square,map_pow]
  · rw [← map_zero φ,start_map,hw.zero]
  · simpa only [← start_map,← middle_map,map_one,map_zero,map_add,map_mul,Function.comp_apply]
      using congrArg φ hw.one
  · intro i hi
    rw [row_map,hw.rows i hi,map_zero]

theorem System.of_map (φ : R →+* S) (hi : Function.Injective φ)
    (hw : System (φ n) (φ v) (φ ∘ k) (φ ∘ h) (p.map φ)) :
    System n v k h p := by
  refine ⟨hi (by rw [map_one]; exact hw.unit),hi ?_,hi ?_,hi ?_,hi ?_,?_⟩
  · rw [map_mul,map_pow]
    exact hw.square
  · rw [← fourth_map,map_zero,hw.fourth]
  · rw [← start_map,map_zero,hw.zero]
  · rw [map_add,map_mul,← start_map,← middle_map,map_one,map_zero]
    exact hw.one
  · intro i hlt
    exact hi (by rw [← row_map,map_zero,hw.rows i hlt])

def Coords.scale (d : R) (p : Coords R) : Coords R :=
  ⟨d*p.m,d*p.u,d*p.y,d*p.c,d*p.l,d*p.A,d*p.w⟩

theorem fourth_scale (d : R) :
    fourthForm n v k (p.scale d) = d^2*fourthForm n v k p := by
  have h₁ : entry1 n v k (p.scale d) = d*entry1 n v k p := by
    simp only [entry1,Coords.scale]; ring
  have h₂ : entry2 n v k (p.scale d) = d*entry2 n v k p := by
    simp only [entry2,h₁]
    simp only [Coords.scale]
    ring
  have h₃ : entry3 n v k (p.scale d) = d*entry3 n v k p := by
    simp only [entry3,h₁,h₂]
    simp only [Coords.scale]
    ring
  have h₄ : entry4 n v k (p.scale d) = d*entry4 n v k p := by
    simp only [entry4,h₁,h₂,h₃]
    simp only [Coords.scale]
    ring
  have ht : squared n v k (p.scale d) = d*squared n v k p := by
    simp only [squared,Coords.scale]; ring
  simp only [fourthForm,h₁,h₂,h₃,h₄,ht]
  simp only [Coords.scale]
  ring

theorem System.scale (hw : System n v k h p) (d : R) : System n v k h (p.scale d) := by
  refine ⟨hw.unit,?_,by rw [fourth_scale,hw.fourth,mul_zero],?_,?_,?_⟩
  · simp only [Coords.scale]
    linear_combination d^2*hw.square
  · have he := hw.zero
    simp only [Coords.scale,start] at he ⊢
    linear_combination d*he
  · have he := hw.one
    simp only [Coords.scale,start,middle] at he ⊢
    linear_combination d*he
  · intro i hi
    have he := hw.rows i hi
    simp only [Coords.scale,row,start,middle,finish] at he ⊢
    linear_combination d*he

theorem System.replace_tail (hw : System n v k h p) {l : R} {h' : ℕ → R}
    (ht : ∀ i, 23 ≤ i → i < 31 → p.l*h i = l*h' i) :
    System n v k h' {p with l := l} := by
  refine ⟨hw.unit,hw.square,hw.fourth,hw.zero,hw.one,?_⟩
  intro i hi
  have he : p.l*resonance k h i = l*resonance k h' i := by
    rw [resonance,resonance,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [mul_left_comm p.l,ht _ (by omega) (by omega),mul_left_comm l]
  change _ + l*resonance k h' i = _
  rw [← he]
  exact hw.rows i hi

end J2.TwoTwenty
