module

public import J2.ThreeEightyNine.EightNumerator
public import J2.Residue.Sample

/-! # Reading a moment at an arbitrary place on a ray -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ} {G H : Plane K} {u v : K} {l j i : ℕ}

def Tested (P Q : Plane K) (p : ℕ) (G : Plane K) (l : ℕ) (v : K) : Prop :=
  Sample (reindex (dir p 1) 66 1 P) (G * zoom (p*4-1) p (invert 4 99 Q)) 66 3000 l v

omit [CharZero K] [IsAlgClosed K] in
theorem Tested.add (h : Tested P Q p G l u) (g : Tested P Q p H l v) :
    Tested P Q p (G+H) l (u+v) := by
  unfold Tested at *
  rw [add_mul]
  exact h.add g

omit [CharZero K] [IsAlgClosed K] in
theorem Tested.pad (h : Tested P Q p G l u) (a : K) (j : ℕ) :
    Tested P Q p (MvPolynomial.C a * (x K^j * G)) (l+j) (a*u) := by
  unfold Tested at *
  simpa only [mul_assoc] using h.pad a j

omit [CharZero K] [IsAlgClosed K] in
theorem Tested.scale (h : Tested P Q p G l u) (a : K) :
    Tested P Q p (MvPolynomial.C a * G) l (a*u) := by simpa using h.pad a 0

namespace Three

omit [CharZero K] [IsAlgClosed K] in
theorem ray (g : Three P Q R T f J p n) (hi : i ≤ 136) (hl : l+p*i+65 = 396*p+j) :
    Tested P Q p (y K^j) l (entry (T j) i 65) := by
  have hp := g.split.pos
  have ht : Residue.Table P Q R 66 99 4 := g.table
  let a := p*4-1
  let d := 4*j+136-i
  have ha : a+1 = p*4 := by unfold a; omega
  have hd : i+d+65*4 = (j+99)*4 := by unfold d; omega
  have he : l+a*j = p*d+a*65 := by
    rcases g.remaining with ⟨rfl,_⟩|⟨rfl,_⟩ <;> unfold a d <;> omega
  have h := g.rows j
  have hw := h.tilt (b := p) (a := 1) (by simpa using g.split.level) ha (a*j+3000)
  rw [ht.invert_moment,map_mul,map_pow,show zoom a p (y K) = x K^a*y K from subst_y _ _,
    mul_pow,← pow_mul,mul_assoc,Nat.cast_one,mul_one] at hw
  obtain ⟨W,hW,hW'⟩ := hw.unpad
  refine ⟨_,W,hW,rfl,?_⟩
  change entry W l 65 = _
  rw [← entry_pad W l 65 (a*j),← hW',he,entry_zoom a hp,h.reverse_entry hd]

omit [CharZero K] [IsAlgClosed K] in
theorem off_ray (g : Three P Q R T f J p n)
    (hl : ¬l+(p*4-1)*j ≡ (p*4-1)*65 [MOD p]) :
    Tested P Q p (y K^j) l 0 := by
  have hp := g.split.pos
  have ht : Residue.Table P Q R 66 99 4 := g.table
  let a := p*4-1
  have ha : a+1 = p*4 := by unfold a; omega
  have h := g.rows j
  have hw := h.tilt (b := p) (a := 1) (by simpa using g.split.level) ha (a*j+3000)
  rw [ht.invert_moment,map_mul,map_pow,show zoom a p (y K) = x K^a*y K from subst_y _ _,
    mul_pow,← pow_mul,mul_assoc,Nat.cast_one,mul_one] at hw
  obtain ⟨W,hW,hW'⟩ := hw.unpad
  refine ⟨_,W,hW,rfl,?_⟩
  change entry W l 65 = _
  rw [← entry_pad W l 65 (a*j),← hW',entry_zoom_zero _ hp hl]

end Three

end J2.ThreeEightyNine.Eights
