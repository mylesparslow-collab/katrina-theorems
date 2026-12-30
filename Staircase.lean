/-
  Katrina's Staircase

  Paint every height 0, 1, 2, ... gold or blue. From a gold height a climb goes up one,
  from a blue height it goes up two, and a step down always goes down one. Count the walks
  that start at height zero, never go below it, and end there after a given number of climbs.

  Main results:
  * `staircase`    : the counts are the large Schroeder numbers 1, 2, 6, 22, 90, ... exactly
                     when height zero is gold and successive gold heights are 2 or 3 apart;
  * `first_wrong`  : for any other coloring, the first count that differs, and by how much;
  * `kurkov`       : the same classification for Mikhail Kurkov's array in OEIS A376317.

  Checked with Lean 4.29.0. No libraries are needed: run `lean Staircase.lean`.
-/

namespace Staircase

/-! ## Definitions -/

/-- `f h = true` means that height `h` is gold, `false` that it is blue. -/
abbrev Coloring := Nat → Bool

/-- How far one climb goes from height `h`. -/
def up (f : Coloring) (h : Nat) : Nat := if f h then 1 else 2

/-- The number of ways to finish a walk that stands at height `h` with `c` climbs still to
make: it never goes below zero and ends at zero. The walker either steps down or climbs. -/
def walks (f : Coloring) : Nat → Nat → Nat
  | 0, _ => 1
  | c + 1, 0 => walks f c (0 + up f 0)
  | c + 1, h + 1 => walks f (c + 1) h + walks f c (h + 1 + up f (h + 1))

/-- `g 0 + g 1 + ... + g n`. -/
def sumTo (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | n + 1 => sumTo g n + g (n + 1)

/-- The large Schroeder numbers (OEIS A006318), by their usual recurrence:
`S 0 = 1` and `S (n+1) = S n + (S 0 * S n + S 1 * S (n-1) + ... + S n * S 0)`. -/
def S : Nat → Nat
  | 0 => 1
  | n + 1 => S n + ((List.finRange (n + 1)).map fun i => S i.1 * S (n - i.1)).sum
termination_by n => n
decreasing_by all_goals (first | omega | (have := i.2; omega))

/-- The rule: height zero is gold, and above each gold height the next gold height is
two or three higher. -/
def Good (f : Coloring) : Prop :=
  f 0 = true ∧ ∀ h, f h = true → f (h + 1) = false ∧ (f (h + 2) = true ∨ f (h + 3) = true)

/-- `Wrong f z a b s`: `z` is gold, the gold heights from `z` upward obey the rule for `a` gaps
of two and `b` gaps of three, in some order, and then break it.
`s = false`: two gold heights in a row. `s = true`: three blue heights in a row. -/
inductive Wrong (f : Coloring) : Nat → Nat → Nat → Bool → Prop
  | tooSoon {z} : f z = true → f (z + 1) = true → Wrong f z 0 0 false
  | tooLate {z} : f z = true → f (z + 1) = false → f (z + 2) = false → f (z + 3) = false →
      Wrong f z 0 0 true
  | two {z a b s} : f z = true → f (z + 1) = false → Wrong f (z + 2) a b s → Wrong f z (a + 1) b s
  | three {z a b s} : f z = true → f (z + 1) = false → f (z + 2) = false → Wrong f (z + 3) a b s →
      Wrong f z a (b + 1) s

/-! ## Sums and the Schroeder numbers -/

theorem sumTo_congr {g g' : Nat → Nat} : ∀ {n}, (∀ i, i ≤ n → g i = g' i) → sumTo g n = sumTo g' n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    show sumTo g n + g (n + 1) = sumTo g' n + g' (n + 1)
    rw [sumTo_congr (n := n) (fun i hi => h i (by omega)), h (n + 1) (Nat.le_refl _)]

theorem sumTo_add (g g' : Nat → Nat) : ∀ n, sumTo (fun i => g i + g' i) n = sumTo g n + sumTo g' n
  | 0 => rfl
  | n + 1 => by
    show sumTo (fun i => g i + g' i) n + (g (n + 1) + g' (n + 1)) = _
    rw [sumTo_add g g' n]; simp only [sumTo]; omega

theorem sumTo_shift (g : Nat → Nat) : ∀ n, sumTo g (n + 1) = g 0 + sumTo (fun i => g (i + 1)) n
  | 0 => rfl
  | n + 1 => by
    show sumTo g (n + 1) + g (n + 2) = g 0 + (sumTo (fun i => g (i + 1)) n + g (n + 2))
    rw [sumTo_shift g n]; omega

theorem finRange_sum (g : Nat → Nat) : ∀ n, ((List.finRange (n + 1)).map fun i => g i.1).sum = sumTo g n := by
  intro n
  have key : ∀ n, ((List.range (n + 1)).map g).sum = sumTo g n := by
    intro n
    induction n with
    | zero => simp [sumTo]
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [sumTo]
  rw [← key n]
  congr 1
  have h : (List.finRange (n + 1)).map (fun i => i.1) = List.range (n + 1) := by
    apply List.ext_getElem <;> simp
  rw [← h, List.map_map]
  rfl

theorem S_succ (n : Nat) : S (n + 1) = S n + sumTo (fun i => S i * S (n - i)) n := by
  rw [S, finRange_sum (fun i => S i * S (n - i))]

/-! ## Counting by color alone -/

/-- For a coloring that obeys the rule, the number of ways to finish depends only on the
climbs left and on how many gold and how many blue heights lie at or below the walker. -/
def U : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | _ + 1, 0, 0 => 0
  | c + 1, 0, b + 1 => U (c + 1) 0 b + U c 1 (b + 2)
  | c + 1, g + 1, b => U (c + 1) g b + U c (g + 1) (b + 1)
termination_by c g b => (c, g, b)

theorem U_zero (g b : Nat) : U 0 g b = 1 := by simp [U]
theorem U_none (c : Nat) : U (c + 1) 0 0 = 0 := by simp [U]
theorem U_gold (c g b : Nat) : U (c + 1) (g + 1) b = U (c + 1) g b + U c (g + 1) (b + 1) := by
  rw [U]

theorem U_both : ∀ c,
    (∀ g b, 2 * U c (g + 1) (b + 2) = U c (g + 1) (b + 1) + U c (g + 2) (b + 2)) ∧
    (∀ g b, U (c + 1) g (b + 1) = U (c + 1) g b + U c (g + 1) (b + 2)) := by
  have second : ∀ c, (∀ g b, 2 * U c (g + 1) (b + 2) = U c (g + 1) (b + 1) + U c (g + 2) (b + 2)) →
      ∀ g b, U (c + 1) g (b + 1) = U (c + 1) g b + U c (g + 1) (b + 2) := by
    intro c hc g
    induction g with
    | zero => intro b; rw [U]
    | succ g ih =>
      intro b
      have h1 : U (c + 1) (g + 1) (b + 1) = U (c + 1) g (b + 1) + U c (g + 1) (b + 2) := U_gold c g (b + 1)
      have h2 := U_gold c g b
      have h3 := ih b
      have h4 := hc g b
      show U (c + 1) (g + 1) (b + 1) = U (c + 1) (g + 1) b + U c (g + 2) (b + 2)
      omega
  intro c
  induction c with
  | zero =>
    have h0 : ∀ g b, 2 * U 0 (g + 1) (b + 2) = U 0 (g + 1) (b + 1) + U 0 (g + 2) (b + 2) := by
      intro g b; simp [U_zero]
    exact ⟨h0, second 0 h0⟩
  | succ c ih =>
    have h0 : ∀ g b, 2 * U (c + 1) (g + 1) (b + 2) =
        U (c + 1) (g + 1) (b + 1) + U (c + 1) (g + 2) (b + 2) := by
      intro g b
      have h1 : U (c + 1) (g + 2) (b + 2) = U (c + 1) (g + 1) (b + 2) + U c (g + 2) (b + 3) :=
        U_gold c (g + 1) (b + 2)
      have h2 : U (c + 1) (g + 1) (b + 2) = U (c + 1) (g + 1) (b + 1) + U c (g + 2) (b + 3) :=
        ih.2 (g + 1) (b + 1)
      omega
    exact ⟨h0, second (c + 1) h0⟩

theorem U_blue (c g b : Nat) : U (c + 1) g (b + 1) = U (c + 1) g b + U c (g + 1) (b + 2) :=
  (U_both c).2 g b

/-- Splitting a count into two independent halves. -/
theorem U_split (g' b' : Nat) : ∀ c g b,
    sumTo (fun i => U i g b * U (c - i) g' b') c = U c (g + g') (b + b') := by
  intro c
  induction c with
  | zero => intro g b; simp [sumTo, U_zero]
  | succ c ihc =>
    -- the effect of the recurrence `U (i+1) x = U (i+1) y + U i z` on the sum
    have move : ∀ gx bx gy bY gz bz, (∀ i, U (i + 1) gx bx = U (i + 1) gy bY + U i gz bz) →
        sumTo (fun i => U i gx bx * U (c + 1 - i) g' b') (c + 1) =
        sumTo (fun i => U i gy bY * U (c + 1 - i) g' b') (c + 1) + U c (gz + g') (bz + b') := by
      intro gx bx gy bY gz bz h
      rw [sumTo_shift, sumTo_shift, ← ihc gz bz]
      have e : sumTo (fun i => U (i + 1) gx bx * U (c + 1 - (i + 1)) g' b') c =
          sumTo (fun i => U (i + 1) gy bY * U (c + 1 - (i + 1)) g' b' +
            U i gz bz * U (c - i) g' b') c := by
        apply sumTo_congr
        intro i _
        rw [h i, Nat.add_mul, Nat.add_sub_add_right]
      rw [e, sumTo_add]
      simp only [U_zero]
      omega
    intro g
    induction g with
    | zero =>
      intro b
      induction b with
      | zero =>
        rw [sumTo_shift]
        have e : sumTo (fun i => U (i + 1) 0 0 * U (c + 1 - (i + 1)) g' b') c = 0 := by
          have : ∀ n, sumTo (fun i => U (i + 1) 0 0 * U (c + 1 - (i + 1)) g' b') n = 0 := by
            intro n
            induction n with
            | zero => simp [sumTo, U_none]
            | succ n ih => simp [sumTo, U_none] at ih ⊢; exact ih
          exact this c
        rw [e]; simp [U_zero]
      | succ b ihb =>
        rw [move 0 (b + 1) 0 b 1 (b + 2) (fun i => U_blue i 0 b), ihb,
          show b + 1 + b' = (b + b') + 1 by omega, U_blue c (0 + g') (b + b'),
          show 1 + g' = 0 + g' + 1 by omega, show b + 2 + b' = b + b' + 2 by omega]
    | succ g ihg =>
      intro b
      rw [move (g + 1) b g b (g + 1) (b + 1) (fun i => U_gold i g b), ihg b,
        show g + 1 + g' = (g + g') + 1 by omega, U_gold c (g + g') (b + b'),
        show b + 1 + b' = b + b' + 1 by omega]

theorem S_eq_U : ∀ n, S n = U n 1 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => simp [S, U_zero]
    | n + 1 =>
      have e : sumTo (fun i => S i * S (n - i)) n = U n 2 2 := by
        rw [← U_split 1 1 n 1 1]
        apply sumTo_congr
        intro i hi
        rw [ih i (by omega), ih (n - i) (by omega)]
      rw [S_succ, ih n (by omega), e]
      have h1 : U (n + 1) 1 1 = U (n + 1) 0 1 + U n 1 2 := U_gold n 0 1
      have h2 : U (n + 1) 0 1 = U (n + 1) 0 0 + U n 1 2 := U_blue n 0 0
      have h3 := U_none n
      have h4 : 2 * U n 1 2 = U n 1 1 + U n 2 2 := (U_both n).1 0 0
      omega

/-! ## A coloring that obeys the rule gives the Schroeder numbers -/

/-- Gold heights among `0, ..., h-1`. -/
def golds (f : Coloring) : Nat → Nat
  | 0 => 0
  | h + 1 => golds f h + if f h then 1 else 0

/-- Blue heights among `0, ..., h-1`. -/
def blues (f : Coloring) : Nat → Nat
  | 0 => 0
  | h + 1 => blues f h + if f h then 0 else 1

theorem Good.three {f : Coloring} (hf : Good f) : ∀ h, f h = true ∨ f (h + 1) = true ∨ f (h + 2) = true := by
  intro h
  induction h with
  | zero => exact Or.inl hf.1
  | succ h ih =>
    rcases ih with ih | ih | ih
    · rcases (hf.2 h ih).2 with h2 | h3
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · exact Or.inl ih
    · exact Or.inr (Or.inl ih)

theorem walks_eq_U {f : Coloring} (hf : Good f) : ∀ c h,
    walks f c h = U c (golds f (h + 1)) (blues f (h + 1)) := by
  intro c
  induction c with
  | zero => intro h; simp [walks, U_zero]
  | succ c ihc =>
    intro h
    induction h with
    | zero =>
      have h0 := hf.1
      have h1 := (hf.2 0 h0).1
      simp only [Nat.zero_add] at h1
      have h2 := U_gold c 0 0
      have h3 := U_none c
      simp only [walks, up, h0, ihc, golds, blues, h1, if_true] at *
      simpa [U_none] using h2.symm
    | succ h ih =>
      simp only [walks]
      rw [ih, ihc]
      cases h1 : f (h + 1) with
      | true =>
        have h2 := (hf.2 _ h1).1
        have e := U_gold c (golds f (h + 1)) (blues f (h + 1))
        simp only [up, h1, if_true]
        rw [show golds f (h + 1 + 1 + 1) = golds f (h + 1) + 1 by simp [golds, h1, h2],
          show blues f (h + 1 + 1 + 1) = blues f (h + 1) + 1 by simp [blues, h1, h2],
          show golds f (h + 1 + 1) = golds f (h + 1) + 1 by simp [golds, h1],
          show blues f (h + 1 + 1) = blues f (h + 1) by simp [blues, h1], e]
      | false =>
        have e := U_blue c (golds f (h + 1)) (blues f (h + 1))
        have key : (f (h + 2) = true ∧ f (h + 3) = false) ∨ (f (h + 2) = false ∧ f (h + 3) = true) := by
          cases h2 : f (h + 2) with
          | true => exact Or.inl ⟨rfl, (hf.2 _ h2).1⟩
          | false =>
            rcases hf.three (h + 1) with h3 | h3 | h3
            · rw [h1] at h3; cases h3
            · rw [show h + 1 + 1 = h + 2 by omega, h2] at h3; cases h3
            · exact Or.inr ⟨rfl, h3⟩
        simp only [up, h1]
        rw [show golds f (h + 1 + (if false = true then 1 else 2) + 1) = golds f (h + 1) + 1 by
              rcases key with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [golds, h1, a, b],
          show blues f (h + 1 + (if false = true then 1 else 2) + 1) = blues f (h + 1) + 2 by
              rcases key with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [blues, h1, a, b],
          show golds f (h + 1 + 1) = golds f (h + 1) by simp [golds, h1],
          show blues f (h + 1 + 1) = blues f (h + 1) + 1 by simp [blues, h1], e]

theorem good_counts {f : Coloring} (hf : Good f) (n : Nat) : walks f (n + 1) 0 = S n := by
  have h0 := hf.1
  have h1 := (hf.2 0 h0).1
  simp only [Nat.zero_add] at h1
  simp only [walks, up, h0, if_true]
  rw [walks_eq_U hf, S_eq_U]
  simp [golds, blues, h0, h1]

/-! ## A coloring that breaks the rule goes wrong at a definite count -/

theorem walks_one (f : Coloring) (h : Nat) : walks f 1 h = h + 1 := by
  induction h with
  | zero => simp [walks]
  | succ h ih =>
    have e : walks f 1 (h + 1) = walks f 1 h + walks f 0 (h + 1 + up f (h + 1)) := by
      conv => lhs; rw [walks]
    rw [e, ih, walks]

/-- With at most two climbs, only the colors at or below the walker matter. -/
theorem walks_low {f r : Coloring} {h : Nat} (hr : ∀ y, y < h → r y = f y) :
    ∀ c, c ≤ 2 → ∀ y, y < h → walks f c y = walks r c y := by
  intro c hc y hy
  match c, hc with
  | 0, _ => simp [walks]
  | 1, _ => rw [walks_one, walks_one]
  | 2, _ =>
    induction y with
    | zero =>
      have e : ∀ g : Coloring, walks g 2 0 = walks g 1 (0 + up g 0) := fun g => by rw [walks]
      rw [e, e, walks_one, walks_one]; simp only [up, hr 0 hy]
    | succ y ih =>
      have e : ∀ g : Coloring, walks g 2 (y + 1) = walks g 2 y + walks g 1 (y + 1 + up g (y + 1)) :=
        fun g => by rw [walks]
      rw [e, e, ih (by omega), walks_one, walks_one]
      simp only [up, hr (y + 1) hy]

/-- One more climb: agreement at every height up to `z + 1` gives agreement up to `z`. -/
theorem walks_lift {f r : Coloring} {h z c : Nat} (hr : ∀ y, y < h → r y = f y) (hz : z < h)
    (gold : f z = true) (agree : ∀ y, y ≤ z + 1 → walks f c y = walks r c y) :
    ∀ y, y ≤ z → walks f (c + 1) y = walks r (c + 1) y := by
  have reach : ∀ y, y ≤ z → y + up f y ≤ z + 1 := by
    intro y hy
    by_cases e : y = z
    · subst e; simp [up, gold]
    · unfold up; split <;> omega
  intro y hy
  induction y with
  | zero =>
    simp only [walks]
    rw [agree _ (reach 0 hy)]
    simp only [up, hr 0 (by omega)]
  | succ y ih =>
    simp only [walks]
    rw [ih (by omega), agree _ (reach (y + 1) hy)]
    simp only [up, hr (y + 1) (by omega)]

/-- `+1` when three blues in a row break the rule, `-1` when two golds do. -/
def sign (s : Bool) : Int := if s then 1 else -1

/-- The extra climb needed to reach a third blue height. -/
def extra (s : Bool) : Nat := if s then 1 else 0

/-- The height at which a pattern first breaks the rule. -/
def breakAt (z a b : Nat) (s : Bool) : Nat := z + 2 * a + 3 * b + (if s then 3 else 1)

theorem Wrong.gold {f : Coloring} {z a b s} (w : Wrong f z a b s) : f z = true := by
  cases w <;> assumption

/-- Compare `f` with any coloring `r` that agrees with it below the break and differs there. -/
theorem compare {f r : Coloring} {z a b s} (w : Wrong f z a b s)
    (hr : ∀ y, y < breakAt z a b s → r y = f y)
    (hd : r (breakAt z a b s) = !(f (breakAt z a b s))) :
    (∀ c, c ≤ a + 2 * b + extra s + 2 → ∀ y, y ≤ z → walks f c y = walks r c y) ∧
    (walks f (a + 2 * b + extra s + 2) (z + 1) : Int) =
      walks r (a + 2 * b + extra s + 2) (z + 1) + sign s * 2 ^ b := by
  have climb : ∀ (g : Coloring) c y, walks g (c + 1) (y + 1) =
      walks g (c + 1) y + walks g c (y + 1 + up g (y + 1)) := fun g c y => by rw [walks]
  have climb2 : ∀ (g : Coloring) y, walks g 2 (y + 1) =
      walks g 2 y + walks g 1 (y + 1 + up g (y + 1)) := fun g y => climb g 1 y
  induction w with
  | @tooSoon z h0 h1 =>
    simp only [breakAt, extra, sign, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at *
    simp only [Bool.false_eq_true, if_false] at *
    have low := walks_low hr
    refine ⟨fun c hc y hy => low c hc y (by omega), ?_⟩
    have e := low 2 (Nat.le_refl 2) z (by omega)
    rw [climb2 f z, climb2 r z, e, walks_one, walks_one]
    simp only [up, h1, hd, Bool.not_true, if_true]
    simp only [Bool.false_eq_true, if_false]
    omega
  | @tooLate z h0 h1 h2 h3 =>
    simp only [breakAt, extra, sign, Nat.mul_zero, Nat.add_zero, Nat.zero_add, if_true] at *
    have low := walks_low hr
    have next := walks_lift (c := 2) hr (by omega : z < z + 3) h0
      (fun y hy => low 2 (Nat.le_refl 2) y (by omega))
    refine ⟨fun c hc y hy => ?_, ?_⟩
    · by_cases e : c ≤ 2
      · exact low c e y (by omega)
      · have : c = 3 := by omega
        subst this; exact next y hy
    · have r1 : r (z + 1) = false := by rw [hr (z + 1) (by omega), h1]
      have e2 := low 2 (Nat.le_refl 2) (z + 2) (by omega)
      show ((walks f (2 + 1) (z + 1) : Nat) : Int) = _
      rw [climb f 2 z, climb r 2 z, next z (Nat.le_refl z)]
      simp only [up, h1, r1, Bool.false_eq_true, if_false]
      rw [show z + 1 + 2 = (z + 2) + 1 by omega, climb2 f (z + 2), climb2 r (z + 2), e2,
        walks_one, walks_one]
      simp only [up, show z + 2 + 1 = z + 3 by omega, h3, hd, Bool.not_false, if_true,
        Bool.false_eq_true, if_false]
      omega
  | @two z a b s h0 h1 w ih =>
    have hb : breakAt z (a + 1) b s = breakAt (z + 2) a b s := by unfold breakAt; omega
    rw [hb] at hr hd
    obtain ⟨i1, i2⟩ := ih hr hd
    have far : z + 3 ≤ breakAt (z + 2) a b s := by unfold breakAt; split <;> omega
    rw [show a + 1 + 2 * b + extra s + 2 = (a + 2 * b + extra s + 2) + 1 by omega]
    have next := walks_lift (c := a + 2 * b + extra s + 2) hr (by omega : z < _) h0
      (fun y hy => i1 _ (Nat.le_refl _) y (by omega))
    refine ⟨fun c hc y hy => ?_, ?_⟩
    · by_cases e : c ≤ a + 2 * b + extra s + 2
      · exact i1 c e y (by omega)
      · have : c = (a + 2 * b + extra s + 2) + 1 := by omega
        subst this; exact next y hy
    · have r1 : r (z + 1) = false := by rw [hr (z + 1) (by omega), h1]
      rw [climb f _ z, climb r _ z, next z (Nat.le_refl z)]
      simp only [up, h1, r1, Bool.false_eq_true, if_false]
      rw [show z + 1 + 2 = z + 2 + 1 by omega]
      omega
  | @three z a b s h0 h1 h2 w ih =>
    have hb : breakAt z a (b + 1) s = breakAt (z + 3) a b s := by unfold breakAt; omega
    rw [hb] at hr hd
    obtain ⟨i1, i2⟩ := ih hr hd
    have far : z + 4 ≤ breakAt (z + 3) a b s := by unfold breakAt; split <;> omega
    generalize hR : a + 2 * b + extra s + 2 = R at i1 i2
    rw [show a + 2 * (b + 1) + extra s + 2 = (R + 1) + 1 by omega]
    have r1 : r (z + 1) = false := by rw [hr (z + 1) (by omega), h1]
    have r2 : r (z + 2) = false := by rw [hr (z + 2) (by omega), h2]
    have h3 := w.gold
    have r3 : r (z + 3) = true := by rw [hr (z + 3) (by omega), h3]
    -- one climb earlier
    have n1 := walks_lift (c := R) hr (by omega : z < _) h0
      (fun y hy => i1 _ (Nat.le_refl _) y (by omega))
    have n1' : walks f (R + 1) (z + 1) = walks r (R + 1) (z + 1) := by
      rw [climb f _ z, climb r _ z, n1 z (Nat.le_refl z)]
      simp only [up, h1, r1, Bool.false_eq_true, if_false]
      rw [i1 _ (Nat.le_refl _) (z + 1 + 2) (by omega)]
    have at2 : (walks f (R + 1) (z + 2) : Int) = walks r (R + 1) (z + 2) + sign s * 2 ^ b := by
      rw [climb f _ (z + 1), climb r _ (z + 1), n1']
      simp only [up, show z + 1 + 1 = z + 2 by omega, h2, r2, Bool.false_eq_true, if_false]
      rw [show z + 2 + 2 = z + 3 + 1 by omega]
      omega
    have at3 : (walks f (R + 1) (z + 3) : Int) = walks r (R + 1) (z + 3) + 2 * (sign s * 2 ^ b) := by
      rw [climb f _ (z + 2), climb r _ (z + 2)]
      simp only [up, show z + 2 + 1 = z + 3 by omega, h3, r3, if_true]
      omega
    have n2 := walks_lift (c := R + 1) hr (by omega : z < _) h0
      (fun y hy => by
        by_cases e : y ≤ z
        · exact n1 y e
        · have : y = z + 1 := by omega
          subst this; exact n1')
    refine ⟨fun c hc y hy => ?_, ?_⟩
    · by_cases e : c ≤ R
      · exact i1 c e y (by omega)
      · by_cases e' : c = R + 1
        · subst e'; exact n1 y hy
        · have : c = R + 1 + 1 := by omega
          subst this; exact n2 y hy
    · rw [climb f _ z, climb r _ z, n2 z (Nat.le_refl z)]
      simp only [up, h1, r1, Bool.false_eq_true, if_false]
      rw [show z + 1 + 2 = z + 3 by omega, show sign s * (2 : Int) ^ (b + 1) = 2 * (sign s * 2 ^ b) by
        rw [Int.pow_succ]; generalize (2 : Int) ^ b = x; unfold sign; split <;> omega]
      omega

/-- From `z` upward the coloring `r` obeys the rule. -/
def GoodFrom (r : Coloring) (z : Nat) : Prop :=
  r z = true ∧ ∀ h, z ≤ h → r h = true → r (h + 1) = false ∧ (r (h + 2) = true ∨ r (h + 3) = true)

/-- Recolor the first wrong height and continue with gold at every second height. -/
theorem repair {f : Coloring} {z a b s} (w : Wrong f z a b s) :
    ∃ r : Coloring, GoodFrom r z ∧ (∀ y, y < breakAt z a b s → r y = f y) ∧
      r (breakAt z a b s) = !(f (breakAt z a b s)) := by
  induction w with
  | @tooSoon z h0 h1 =>
    refine ⟨fun y => if y ≤ z then f y else decide ((y - z) % 2 = 0), ⟨by simp [h0], ?_⟩, ?_, ?_⟩
    · intro h hz hh
      have hh' : (h - z) % 2 = 0 := by
        by_cases e : h ≤ z
        · have : h = z := by omega
          subst this; simp
        · simpa [e] using hh
      have e1 : ¬ (h + 1 ≤ z) := by omega
      have e2 : ¬ (h + 2 ≤ z) := by omega
      simp only [e1, e2, if_false, decide_eq_false_iff_not, decide_eq_true_eq]
      exact ⟨by omega, Or.inl (by omega)⟩
    · intro y hy; simp only [breakAt, Bool.false_eq_true, if_false] at hy
      have : y ≤ z := by omega
      simp [this]
    · simp only [breakAt, Bool.false_eq_true, if_false, Nat.mul_zero, Nat.add_zero, h1]
      have e1 : ¬ (z + 1 ≤ z) := by omega
      simp [e1]
  | @tooLate z h0 h1 h2 h3 =>
    refine ⟨fun y => if y ≤ z + 2 then f y else decide ((y - z) % 2 = 1), ⟨by simp [h0], ?_⟩, ?_, ?_⟩
    · intro h hz hh
      by_cases e : h ≤ z + 2
      · have : h = z ∨ h = z + 1 ∨ h = z + 2 := by omega
        rcases this with rfl | rfl | rfl
        · simp [h1]
        · simp [h1] at hh
        · simp [h2] at hh
      · have hh' : (h - z) % 2 = 1 := by simpa [e] using hh
        have e1 : ¬ (h + 1 ≤ z + 2) := by omega
        have e2 : ¬ (h + 2 ≤ z + 2) := by omega
        simp only [e1, e2, if_false, decide_eq_false_iff_not, decide_eq_true_eq]
        exact ⟨by omega, Or.inl (by omega)⟩
    · intro y hy; simp only [breakAt, if_true] at hy
      have : y ≤ z + 2 := by omega
      simp [this]
    · simp only [breakAt, if_true, Nat.mul_zero, Nat.add_zero, h3]
      have e1 : ¬ (z + 3 ≤ z + 2) := by omega
      simp [e1]
  | @two z a b s h0 h1 w ih =>
    obtain ⟨r, ⟨g1, g2⟩, hr, hd⟩ := ih
    have hb : breakAt z (a + 1) b s = breakAt (z + 2) a b s := by unfold breakAt; omega
    have far : z + 3 ≤ breakAt (z + 2) a b s := by unfold breakAt; split <;> omega
    refine ⟨r, ⟨by rw [hr z (by omega), h0], ?_⟩, by rw [hb]; exact hr, by rw [hb]; exact hd⟩
    intro h hz hh
    by_cases e : h = z
    · subst e; exact ⟨by rw [hr _ (by omega), h1], Or.inl g1⟩
    · by_cases e' : h = z + 1
      · subst e'; rw [hr _ (by omega), h1] at hh; cases hh
      · exact g2 h (by omega) hh
  | @three z a b s h0 h1 h2 w ih =>
    obtain ⟨r, ⟨g1, g2⟩, hr, hd⟩ := ih
    have hb : breakAt z a (b + 1) s = breakAt (z + 3) a b s := by unfold breakAt; omega
    have far : z + 4 ≤ breakAt (z + 3) a b s := by unfold breakAt; split <;> omega
    refine ⟨r, ⟨by rw [hr z (by omega), h0], ?_⟩, by rw [hb]; exact hr, by rw [hb]; exact hd⟩
    intro h hz hh
    by_cases e : h = z
    · subst e; exact ⟨by rw [hr _ (by omega), h1], Or.inr g1⟩
    · by_cases e' : h = z + 1
      · subst e'; rw [hr _ (by omega), h1] at hh; cases hh
      · by_cases e'' : h = z + 2
        · subst e''; rw [hr _ (by omega), h2] at hh; cases hh
        · exact g2 h (by omega) hh

/-- **The first wrong count.** Suppose the gold heights from zero obey the rule for `a` gaps of
two and `b` gaps of three, in any order, and then break it. All counts with fewer climbs are
Schroeder numbers. The next is off by exactly `2 ^ b`: too small by that much when two gold
heights are adjacent (`s = false`), too large when three blue heights are (`s = true`).
Nothing above the break matters. -/
theorem first_wrong {f : Coloring} {a b s} (w : Wrong f 0 a b s) :
    (∀ n, n < a + 2 * b + extra s + 2 → walks f (n + 1) 0 = S n) ∧
    (walks f (a + 2 * b + extra s + 3) 0 : Int) = S (a + 2 * b + extra s + 2) + sign s * 2 ^ b := by
  obtain ⟨r, g, hr, hd⟩ := repair w
  have good : Good r := ⟨g.1, fun h hh => g.2 h (Nat.zero_le h) hh⟩
  obtain ⟨c1, c2⟩ := compare w hr hd
  have h0 := w.gold
  have r0 := g.1
  have start : ∀ n, walks f (n + 1) 0 = walks f n 1 ∧ walks r (n + 1) 0 = walks r n 1 := by
    intro n; simp only [walks, up, h0, r0, if_true]; simp
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [← good_counts good n]
    exact c1 (n + 1) (by omega) 0 (Nat.le_refl 0)
  · rw [← good_counts good]
    rw [show a + 2 * b + extra s + 3 = (a + 2 * b + extra s + 2) + 1 by omega, (start _).1, (start _).2]
    simpa using c2

/-- If height zero is blue, the second count is 3 and not 2. -/
theorem blue_start {f : Coloring} (h0 : f 0 = false) : walks f 1 0 = 1 ∧ walks f 2 0 = 3 := by
  constructor
  · simp [walks]
  · have : walks f 2 0 = walks f 1 (0 + up f 0) := by rw [walks]
    rw [this, walks_one]; simp [up, h0]

/-- A coloring with gold at zero that breaks the rule has a first wrong height. -/
theorem exists_wrong {f : Coloring} : ∀ k z h, h = z + k → f z = true → f h = true →
    ¬ (f (h + 1) = false ∧ (f (h + 2) = true ∨ f (h + 3) = true)) → ∃ a b s, Wrong f z a b s := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro z h hk hz hh bad
    cases h1 : f (z + 1) with
    | true => exact ⟨0, 0, false, .tooSoon hz h1⟩
    | false =>
      have nz1 : h ≠ z + 1 := by intro e; rw [e, h1] at hh; cases hh
      cases h2 : f (z + 2) with
      | true =>
        have nz : h ≠ z := by intro e; subst e; exact bad ⟨h1, Or.inl h2⟩
        obtain ⟨a, b, s, w⟩ := ih (k - 2) (by omega) (z + 2) h (by omega) h2 hh bad
        exact ⟨a + 1, b, s, .two hz h1 w⟩
      | false =>
        have nz2 : h ≠ z + 2 := by intro e; rw [e, h2] at hh; cases hh
        cases h3 : f (z + 3) with
        | true =>
          have nz : h ≠ z := by intro e; subst e; exact bad ⟨h1, Or.inr h3⟩
          obtain ⟨a, b, s, w⟩ := ih (k - 3) (by omega) (z + 3) h (by omega) h3 hh bad
          exact ⟨a, b + 1, s, .three hz h1 h2 w⟩
        | false => exact ⟨0, 0, true, .tooLate hz h1 h2 h3⟩

/-- **Katrina's Staircase.** The walks with 1, 2, 3, 4, 5, ... climbs number 1, 2, 6, 22, 90, ...,
the large Schroeder numbers, exactly when height zero is gold and successive gold heights are
always two or three apart. -/
theorem staircase (f : Coloring) : (∀ n, walks f (n + 1) 0 = S n) ↔ Good f := by
  refine ⟨fun h => ?_, good_counts⟩
  have h0 : f 0 = true := by
    cases e : f 0 with
    | true => rfl
    | false =>
      have h1 := h 1
      rw [(blue_start e).2, show S 1 = 2 by decide +kernel] at h1
      omega
  refine ⟨h0, fun k hk => Classical.byContradiction fun bad => ?_⟩
  obtain ⟨a, b, s, w⟩ := exists_wrong k 0 k (by omega) h0 hk bad
  have h1 := (first_wrong w).2
  rw [h (a + 2 * b + extra s + 2)] at h1
  have pos : (0 : Int) < 2 ^ b := Int.pow_pos (by omega)
  generalize (2 : Int) ^ b = x at h1 pos
  unfold sign at h1
  split at h1 <;> omega

/-! ## Kurkov's array -/

/-- The array of OEIS A376317 for a shift `f` with values 0 and 1. -/
def P (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, m => if m ≤ n + 1 then P f n m else P f (n + 1) (m - 1) + P f n (m + f (m - (n + 1)))
termination_by n m => (n, m)
decreasing_by all_goals simp_wf; omega

/-- Paint height zero gold, and height `d > 0` gold when the shift is `f d = 0`. -/
def paint (f : Nat → Nat) : Coloring := fun d => d == 0 || f d == 0

theorem P_eq_walks {f : Nat → Nat} (hf : ∀ d, f d = 0 ∨ f d = 1) : ∀ n h,
    P f n (n + h) = walks (paint f) n h := by
  intro n
  induction n with
  | zero => intro h; simp [P, walks]
  | succ n ihn =>
    intro h
    induction h with
    | zero =>
      rw [P]; simp only [Nat.add_zero, Nat.le_refl, if_true, walks]
      rw [ihn 1]; simp [up, paint]
    | succ h ihh =>
      rw [P]
      have e : ¬ (n + 1 + (h + 1) ≤ n + 1) := by omega
      simp only [e, if_false, walks]
      rw [show n + 1 + (h + 1) - 1 = n + 1 + h by omega, ihh,
        show n + 1 + (h + 1) - (n + 1) = h + 1 by omega,
        show n + 1 + (h + 1) + f (h + 1) = n + (h + 2 + f (h + 1)) by omega, ihn]
      congr 2
      rcases hf (h + 1) with e | e <;> simp [up, paint, e]

/-- **Every shift that works in Kurkov's array.** The diagonal of the array is the sequence of
large Schroeder numbers exactly when 0 and the positive `d` with `f d = 0` are always two or
three apart. The two cases in OEIS A376317 are the shifts with all gaps two and all gaps three. -/
theorem kurkov {f : Nat → Nat} (hf : ∀ d, f d = 0 ∨ f d = 1) :
    (∀ n, P f (n + 1) (n + 1) = S n) ↔ Good (paint f) := by
  rw [← staircase]
  constructor <;> intro h n
  · rw [← h n, ← P_eq_walks hf (n + 1) 0]
  · rw [← h n, ← P_eq_walks hf (n + 1) 0]

/-- Kurkov's first case: `f d = d mod 2`. -/
theorem kurkov_two (n : Nat) : P (fun d => d % 2) (n + 1) (n + 1) = S n := by
  refine (kurkov (fun d => by omega)).2 ⟨by simp [paint], fun h hh => ?_⟩ n
  simp only [paint, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at *
  omega

/-- Kurkov's second case: `f d = 0` when 3 divides `d`, and 1 otherwise. -/
theorem kurkov_three (n : Nat) : P (fun d => if d % 3 = 0 then 0 else 1) (n + 1) (n + 1) = S n := by
  refine (kurkov (fun d => by split <;> simp)).2 ⟨by simp [paint], fun h hh => ?_⟩ n
  have e : ∀ d, paint (fun d => if d % 3 = 0 then 0 else 1) d = decide (d % 3 = 0) := by
    intro d; unfold paint
    by_cases h : d % 3 = 0
    · simp [h]
    · have : d ≠ 0 := by omega
      simp [h, this]
  simp only [e, decide_eq_true_eq, decide_eq_false_iff_not] at *
  omega

/-- OEIS A376317 itself, `f d = 0` when 4 divides `d`. The rule breaks at height 3, a third blue
in a row, so its fourth term is 22 + 1 = 23. -/
theorem A376317_fourth : P (fun d => if d % 4 = 0 then 0 else 1) 4 4 = 23 := by
  have w : Wrong (paint fun d => if d % 4 = 0 then 0 else 1) 0 0 0 true :=
    .tooLate (by simp [paint]) (by simp [paint]) (by simp [paint]) (by simp [paint])
  have h := (first_wrong w).2
  have s3 : S (0 + 2 * 0 + extra true + 2) = 22 := by decide +kernel
  rw [s3] at h
  rw [P_eq_walks (fun d => by split <;> simp) 4 0]
  have h' : ((walks (paint fun d => if d % 4 = 0 then 0 else 1) 4 0 : Nat) : Int) = 23 := h
  omega

end Staircase

#print axioms Staircase.staircase
#print axioms Staircase.first_wrong
#print axioms Staircase.kurkov
