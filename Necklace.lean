/-
  Katrina's Necklace

  Beads of `p` colors sit on a ring. On each tick every bead takes the difference between
  its color and its left neighbor's, read modulo `p`. (With two colors, a bead turns black
  if it differs from its left neighbor and white if it matches.) Count the different
  necklaces seen along the way, up to turning the ring, that are not entirely white.

  Main results:
  * `necklace`     : for a prime number `p` of colors, putting `q - 1` white beads after every
                     bead multiplies that count by `q`, for every starting necklace, exactly
                     when `q` is a power of `p`;
  * `necklace_any` : when the number of colors is not prime, no stretch works except `q = 1`;
  * `kagey_first`  : the first conjecture in OEIS A355255 follows.

  Checked with Lean 4.29.0. No libraries are needed: run `lean Necklace.lean`.
-/

namespace Necklace

/-! ## Definitions -/

/-- A ring of `n` beads is written as a pattern on all the integers that repeats every `n`
places. Colors are integers read modulo `p`; white is 0. -/
abbrev Word := Int → Int

/-- `w` is a ring of `n` beads in `p` colors. -/
def Beads (p n : Nat) (w : Word) : Prop := ∀ i, (p : Int) ∣ w (i + n) - w i

/-- One tick: each bead minus its left neighbor. -/
def tick (w : Word) : Word := fun i => w i - w (i - 1)

/-- `t` ticks. -/
def ticks : Nat → Word → Word
  | 0, w => w
  | t + 1, w => tick (ticks t w)

/-- Every bead is white. -/
def Blank (p : Nat) (w : Word) : Prop := ∀ i, (p : Int) ∣ w i

/-- The same necklace: one pattern is a turn of the other. -/
def Same (p : Nat) (u v : Word) : Prop := ∃ s : Int, ∀ i, (p : Int) ∣ u (i + s) - v i

/-- Put `q - 1` white beads after every bead. -/
def stretch (q : Nat) (w : Word) : Word := fun i => if (q : Int) ∣ i then w (i / q) else 0

/-- `Count p w T`: starting from `w`, exactly `T` different necklaces that are not entirely
white are ever seen. Those at times `0, ..., T-1` are not white and are pairwise different, and
at time `T` the ring is white or repeats one of them, so nothing new can follow
(see `Count.exhausts`). -/
structure Count (p : Nat) (w : Word) (T : Nat) : Prop where
  colored : ∀ t, t < T → ¬ Blank p (ticks t w)
  different : ∀ s t, s < t → t < T → ¬ Same p (ticks s w) (ticks t w)
  done : Blank p (ticks T w) ∨ ∃ s, s < T ∧ Same p (ticks s w) (ticks T w)

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-! ## Ticking, turning and working modulo `p` -/

/-- Equal colors everywhere. -/
def Cong (p : Nat) (u v : Word) : Prop := ∀ i, (p : Int) ∣ u i - v i

/-- Turn the ring by `s` places. -/
def shift (s : Int) (w : Word) : Word := fun i => w (i + s)

theorem dvd_of_sub {p a b x : Int} (ha : p ∣ a) (hb : p ∣ b) (e : x = a - b) : p ∣ x :=
  e ▸ Int.dvd_sub ha hb
theorem dvd_of_add {p a b x : Int} (ha : p ∣ a) (hb : p ∣ b) (e : x = a + b) : p ∣ x :=
  e ▸ Int.dvd_add ha hb
theorem dvd_of_eq {p a x : Int} (ha : p ∣ a) (e : x = a) : p ∣ x := e ▸ ha
theorem dvd_of_neg {p a x : Int} (ha : p ∣ a) (e : x = -a) : p ∣ x :=
  dvd_of_sub (Int.dvd_zero p) ha (by omega)

theorem Cong.rfl' {p u} : Cong p u u := fun i => by simp
theorem Cong.symm {p u v} (h : Cong p u v) : Cong p v u := fun i => dvd_of_neg (h i) (by omega)
theorem Cong.trans {p u v w} (h : Cong p u v) (k : Cong p v w) : Cong p u w :=
  fun i => dvd_of_add (h i) (k i) (by omega)
theorem Cong.tick {p u v} (h : Cong p u v) : Cong p (tick u) (tick v) :=
  fun i => dvd_of_sub (h i) (h (i - 1)) (by simp only [Necklace.tick]; omega)
theorem Cong.ticks {p u v} (h : Cong p u v) : ∀ t, Cong p (ticks t u) (ticks t v)
  | 0 => h
  | t + 1 => (Cong.ticks h t).tick
theorem Cong.shift {p u v} (h : Cong p u v) (s : Int) : Cong p (shift s u) (shift s v) :=
  fun i => h (i + s)
theorem Cong.blank {p u v} (h : Cong p u v) (b : Blank p u) : Blank p v :=
  fun i => dvd_of_sub (b i) (h i) (by omega)

theorem tick_shift (s : Int) (w : Word) : tick (shift s w) = shift s (tick w) := by
  funext i; simp only [tick, shift]; rw [show i - 1 + s = i + s - 1 by omega]
theorem ticks_shift (s : Int) (w : Word) : ∀ t, ticks t (shift s w) = shift s (ticks t w)
  | 0 => rfl
  | t + 1 => by simp only [ticks]; rw [ticks_shift s w t, tick_shift]
theorem ticks_add (w : Word) (b : Nat) : ∀ a, ticks (a + b) w = ticks a (ticks b w)
  | 0 => by simp [ticks]
  | a + 1 => by rw [show a + 1 + b = (a + b) + 1 by omega]; simp only [ticks]; rw [ticks_add w b a]

theorem Blank.tick {p u} (h : Blank p u) : Blank p (tick u) := fun i => Int.dvd_sub (h i) (h (i - 1))
theorem Blank.ticks {p u} (h : Blank p u) : ∀ t, Blank p (ticks t u)
  | 0 => h
  | t + 1 => (Blank.ticks h t).tick

theorem Same.rfl' {p u} : Same p u u := ⟨0, fun i => by simp⟩
theorem Same.symm {p u v} (h : Same p u v) : Same p v u := by
  obtain ⟨s, h⟩ := h
  refine ⟨-s, fun i => dvd_of_neg (h (i + -s)) ?_⟩
  rw [show i + -s + s = i by omega]; omega
theorem Same.trans {p u v w} (h : Same p u v) (k : Same p v w) : Same p u w := by
  obtain ⟨s, h⟩ := h; obtain ⟨t, k⟩ := k
  refine ⟨t + s, fun i => dvd_of_add (h (i + t)) (k i) ?_⟩
  rw [show i + (t + s) = i + t + s by omega]; omega
theorem Cong.same {p u v} (h : Cong p u v) : Same p u v := ⟨0, fun i => by simpa using h i⟩
theorem Same.ticks {p u v} (h : Same p u v) (t : Nat) : Same p (ticks t u) (ticks t v) := by
  obtain ⟨s, h⟩ := h
  have := Cong.ticks (u := shift s u) (v := v) h t
  rw [ticks_shift] at this
  exact ⟨s, this⟩
theorem Same.blank {p u v} (h : Same p u v) (b : Blank p u) : Blank p v := by
  obtain ⟨s, h⟩ := h
  exact fun i => dvd_of_sub (b (i + s)) (h i) (by omega)

/-- `Count` is what it says: every necklace ever seen that is not white is one of the first `T`. -/
theorem Count.exhausts {p w T} (c : Count p w T) : ∀ t, ¬ Blank p (ticks t w) →
    ∃ s, s < T ∧ Same p (ticks s w) (ticks t w) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro ht
    by_cases h : t < T
    · exact ⟨t, h, Same.rfl'⟩
    · have e : t = (t - T) + T := by omega
      rcases c.done with b | ⟨s, hs, m⟩
      · exact absurd (by rw [e, ticks_add]; exact b.ticks _) ht
      · have m' := m.ticks (t - T)
        rw [← ticks_add, ← ticks_add, ← e] at m'
        obtain ⟨s', hs', m''⟩ := ih (t - T + s) (by omega) (fun b => ht (m'.blank b))
        exact ⟨s', hs', m''.trans m'⟩

theorem Count.unique {p w T T'} (c : Count p w T) (c' : Count p w T') : T = T' := by
  have key : ∀ {A B}, Count p w A → Count p w B → ¬ A < B := by
    intro A B a b h
    rcases a.done with x | ⟨s, hs, m⟩
    · exact b.colored A h x
    · exact b.different s A hs h m
  have h1 := key c c'
  have h2 := key c' c
  omega

/-! ## Primes and signed binomial coefficients -/

theorem IsPrime.pos {p} (h : IsPrime p) : 0 < p := by have := h.1; omega

theorem IsPrime.dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have g : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with g | g
      · exact g
      · exact absurd (g ▸ Nat.gcd_dvd_right p a) ha
    exact Nat.Coprime.dvd_of_dvd_mul_left g h

theorem IsPrime.dvd_mul {p : Nat} (hp : IsPrime p) {a b : Int} (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  rcases hp.dvd_mul_nat h with h | h
  · exact Or.inl (Int.ofNat_dvd_left.2 h)
  · exact Or.inr (Int.ofNat_dvd_left.2 h)

theorem not_dvd_small {p r : Nat} (h0 : 0 < r) (h : r < p) : ¬ (p : Int) ∣ (r : Int) := by
  intro d
  have := Nat.le_of_dvd h0 (Int.ofNat_dvd.1 d)
  omega

/-- The coefficient of `x ^ r` in `(1 - x) ^ j`. -/
def coef : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, 0 => coef j 0
  | j + 1, r + 1 => coef j (r + 1) - coef j r

theorem coef_zero : ∀ j, coef j 0 = 1
  | 0 => rfl
  | j + 1 => coef_zero j

theorem coef_big : ∀ j r, j < r → coef j r = 0
  | 0, r + 1, _ => rfl
  | j + 1, r + 1, h => by
    simp only [coef]; rw [coef_big j (r + 1) (by omega), coef_big j r (by omega)]; rfl

theorem coef_absorb : ∀ j r : Nat, ((r : Int) + 1) * coef (j + 1) (r + 1) = -(((j : Int) + 1) * coef j r)
  | 0, 0 => by decide
  | 0, r + 1 => by simp [coef]
  | j + 1, 0 => by
    have h := coef_absorb j 0
    have e : coef (j + 1 + 1) (0 + 1) = coef (j + 1) (0 + 1) - coef (j + 1) 0 := rfl
    rw [e]
    simp only [coef_zero] at h ⊢
    push_cast at h ⊢
    omega
  | j + 1, r + 1 => by
    have h1 := coef_absorb j (r + 1)
    have h2 := coef_absorb j r
    have e : coef (j + 1 + 1) (r + 1 + 1) = coef (j + 1) (r + 1 + 1) - coef (j + 1) (r + 1) := rfl
    have e' : coef (j + 1) (r + 1) = coef j (r + 1) - coef j r := rfl
    push_cast at h1 h2 ⊢
    grind

/-- A prime divides every inner coefficient of `(1 - x) ^ p`. -/
theorem coef_prime {p : Nat} (hp : IsPrime p) {r : Nat} (h0 : 0 < r) (h : r < p) :
    (p : Int) ∣ coef p r := by
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have e := coef_absorb j r
  have d : ((j + 1 : Nat) : Int) ∣ ((r + 1 : Nat) : Int) * coef (j + 1) (r + 1) := by
    push_cast; rw [e]
    exact dvd_of_neg (Int.dvd_mul_right _ _) rfl
  rcases hp.dvd_mul d with d | d
  · exact absurd d (not_dvd_small h0 h)
  · exact d

theorem coef_last {p : Nat} (hp : IsPrime p) : ∀ r, r < p → (p : Int) ∣ coef (p - 1) r - 1
  | 0, _ => by simp [coef_zero]
  | r + 1, h => by
    have h1 := coef_last hp r (by omega)
    have h2 := coef_prime hp (Nat.succ_pos r) h
    have e : coef p (r + 1) = coef (p - 1) (r + 1) - coef (p - 1) r := by
      conv => lhs; rw [show p = p - 1 + 1 by omega]
      rfl
    exact dvd_of_add h2 h1 (by rw [Nat.succ_eq_add_one, e]; omega)

theorem coef_ne {p : Nat} (hp : IsPrime p) : ∀ r j, r ≤ j → j < p → ¬ (p : Int) ∣ coef j r
  | 0, j, _, _ => by
    rw [coef_zero]; intro d
    have := hp.1
    have := Int.le_of_dvd (by omega) d
    omega
  | r + 1, 0, h, _ => by omega
  | r + 1, j + 1, h, hj => by
    intro d
    have e := coef_absorb j r
    have d' : (p : Int) ∣ ((j + 1 : Nat) : Int) * coef j r := by
      push_cast
      exact dvd_of_neg (Int.dvd_mul_of_dvd_right d) (by rw [e]; omega)
    rcases hp.dvd_mul d' with d' | d'
    · exact not_dvd_small (Nat.succ_pos j) hj d'
    · exact coef_ne hp r j (by omega) (by omega) d'

/-! ## Ticking a stretched necklace -/

theorem place (p : Nat) (h : 0 < p) (i : Int) : ∃ (m : Int) (r : Nat), r < p ∧ i = p * m + r := by
  refine ⟨i / p, (i % p).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos i (by omega : (0 : Int) < p)
    have := Int.emod_nonneg i (by omega : (p : Int) ≠ 0)
    omega
  · have := Int.emod_nonneg i (by omega : (p : Int) ≠ 0)
    rw [Int.toNat_of_nonneg this]
    exact (Int.mul_ediv_add_emod i p).symm

theorem stretch_at {p : Nat} (h : 0 < p) (u : Word) (m : Int) {r : Nat} (hr : r < p) :
    stretch p u (p * m + r) = if r = 0 then u m else 0 := by
  unfold stretch
  by_cases e : r = 0
  · subst e
    simp only [Int.natCast_zero, Int.add_zero, if_true]
    rw [if_pos (Int.dvd_mul_right _ _), Int.mul_ediv_cancel_left _ (by omega)]
  · have : ¬ (p : Int) ∣ p * m + r := by
      rw [Int.dvd_add_right (Int.dvd_mul_right _ _)]
      exact not_dvd_small (by omega) hr
    simp [this, e]

/-- After `j < p` ticks, the beads in place `r` of each group carry `coef j r` times the original. -/
theorem ticks_stretch {p : Nat} (h : 0 < p) (u : Word) : ∀ j, j < p → ∀ (m : Int) (r : Nat), r < p →
    ticks j (stretch p u) (p * m + r) = coef j r * u m := by
  intro j
  induction j with
  | zero =>
    intro _ m r hr
    simp only [ticks]
    rw [stretch_at h u m hr]
    match r with
    | 0 => simp [coef]
    | r + 1 => simp [coef]
  | succ j ih =>
    intro hj m r hr
    simp only [ticks, tick]
    rw [ih (by omega) m r hr]
    match r with
    | 0 =>
      rw [show (p : Int) * m + ((0 : Nat) : Int) - 1 = p * (m - 1) + ((p - 1 : Nat) : Int) by
        rw [Int.mul_sub]; omega, ih (by omega) (m - 1) (p - 1) (by omega),
        coef_big j (p - 1) (by omega), coef_zero, coef_zero]
      omega
    | r + 1 =>
      rw [show (p : Int) * m + ((r + 1 : Nat) : Int) - 1 = p * m + (r : Int) by push_cast; omega,
        ih (by omega) m r (by omega)]
      simp only [coef]
      rw [Int.sub_mul]

/-- After `p` ticks, a stretched necklace is the next pattern, stretched. -/
theorem ticks_stretch_prime {p : Nat} (hp : IsPrime p) (u : Word) :
    Cong p (ticks p (stretch p u)) (stretch p (tick u)) := by
  intro i
  have h := hp.pos
  obtain ⟨m, r, hr, rfl⟩ := place p h i
  rw [stretch_at h _ m hr]
  have e : ticks p (stretch p u) (p * m + r) =
      ticks (p - 1) (stretch p u) (p * m + r) - ticks (p - 1) (stretch p u) (p * m + r - 1) := by
    conv => lhs; rw [show p = p - 1 + 1 by omega]
    simp only [ticks, tick]
    rw [show p - 1 + 1 = p by omega]
  rw [e, ticks_stretch h u (p - 1) (by omega) m r hr]
  match r with
  | 0 =>
    rw [show (p : Int) * m + ((0 : Nat) : Int) - 1 = p * (m - 1) + ((p - 1 : Nat) : Int) by
      rw [Int.mul_sub]; omega, ticks_stretch h u (p - 1) (by omega) (m - 1) (p - 1) (by omega), coef_zero]
    have d := Int.dvd_mul_of_dvd_left (c := u (m - 1)) (coef_last hp (p - 1) (by omega))
    refine dvd_of_neg d ?_
    simp only [if_true, tick]
    rw [Int.sub_mul]
    omega
  | r + 1 =>
    rw [show (p : Int) * m + ((r + 1 : Nat) : Int) - 1 = p * m + (r : Int) by push_cast; omega,
      ticks_stretch h u (p - 1) (by omega) m r (by omega)]
    have d := Int.dvd_mul_of_dvd_left (c := u m) (coef_prime hp (Nat.succ_pos r) hr)
    have e : coef p (r + 1) = coef (p - 1) (r + 1) - coef (p - 1) r := by
      conv => lhs; rw [show p = p - 1 + 1 by omega]
      rfl
    refine dvd_of_eq d ?_
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_eq_add_one]
    rw [e, Int.sub_mul]; omega

theorem stretch_cong {p q : Nat} {u v : Word} (h : Cong p u v) : Cong p (stretch q u) (stretch q v) := by
  intro i; unfold stretch
  by_cases e : (q : Int) ∣ i
  · simpa [e] using h (i / q)
  · simp [e]

theorem ticks_stretch_mul {p : Nat} (hp : IsPrime p) (w : Word) : ∀ k,
    Cong p (ticks (p * k) (stretch p w)) (stretch p (ticks k w))
  | 0 => Cong.rfl'
  | k + 1 => by
    rw [show p * (k + 1) = p + p * k by rw [Nat.mul_succ]; omega, ticks_add]
    exact ((ticks_stretch_mul hp w k).ticks p).trans (ticks_stretch_prime hp (ticks k w))

theorem stretch_blank {q p : Nat} {u : Word} (h : Blank p u) : Blank p (stretch q u) := by
  intro i; unfold stretch; split
  · exact h _
  · exact Int.dvd_zero _

theorem stretch_same {q p : Nat} (hq : 0 < q) {u v : Word} (h : Same p u v) :
    Same p (stretch q u) (stretch q v) := by
  obtain ⟨s, h⟩ := h
  refine ⟨q * s, fun i => ?_⟩
  unfold stretch
  by_cases e : (q : Int) ∣ i
  · rw [if_pos e, if_pos (Int.dvd_add e (Int.dvd_mul_right _ _)),
      Int.add_mul_ediv_left _ _ (by omega)]
    exact h _
  · rw [if_neg e, if_neg (fun d => e ((Int.dvd_add_left (Int.dvd_mul_right _ _)).1 d))]
    simp

theorem blank_of_phase {p : Nat} (h : 0 < p) {u : Word} {j : Nat} (hj : j < p)
    (b : Blank p (ticks j (stretch p u))) : Blank p u := by
  intro m
  have := b (p * m + ((0 : Nat) : Int))
  rwa [ticks_stretch h u j hj m 0 h, coef_zero, Int.one_mul] at this

/-- Two patterns seen between the marked times can agree only at the same phase, and only if
the original patterns agree. -/
theorem same_phase {p : Nat} (hp : IsPrime p) {u v : Word} (hu : ¬ Blank p u) (hv : ¬ Blank p v)
    {j k : Nat} (hj : j < p) (hk : k < p)
    (h : Same p (ticks j (stretch p u)) (ticks k (stretch p v))) : j = k ∧ Same p u v := by
  have h0 := hp.pos
  obtain ⟨s, h⟩ := h
  obtain ⟨σ, ρ, hρ, rfl⟩ := place p h0 s
  -- reading both patterns at place `r` of group `m`
  have low : ∀ (m : Int) (r : Nat), r + ρ < p →
      (p : Int) ∣ coef j (r + ρ) * u (m + σ) - coef k r * v m := by
    intro m r hr
    have := h (p * m + r)
    rwa [show (p : Int) * m + r + (p * σ + ρ) = p * (m + σ) + ((r + ρ : Nat) : Int) by
        rw [Int.mul_add]; push_cast; omega,
      ticks_stretch h0 u j hj _ _ hr, ticks_stretch h0 v k hk m r (by omega)] at this
  have high : ∀ (m : Int) (r : Nat), r < p → p ≤ r + ρ →
      (p : Int) ∣ coef j (r + ρ - p) * u (m + σ + 1) - coef k r * v m := by
    intro m r hr hr'
    have := h (p * m + r)
    rwa [show (p : Int) * m + r + (p * σ + ρ) = p * (m + σ + 1) + ((r + ρ - p : Nat) : Int) by
        rw [Int.mul_add, Int.mul_add]; omega,
      ticks_stretch h0 u j hj _ _ (by omega), ticks_stretch h0 v k hk m r hr] at this
  have cancel : ∀ {j r : Nat} {x : Int}, r ≤ j → j < p → (p : Int) ∣ coef j r * x → (p : Int) ∣ x := by
    intro j r x h1 h2 d
    rcases hp.dvd_mul d with d | d
    · exact absurd d (coef_ne hp r j h1 h2)
    · exact d
  by_cases e : ρ = 0
  · subst e
    have hjk : ¬ j < k := fun hlt => hv fun m => by
      have := low m k (by omega)
      rw [coef_big j (k + 0) (by omega), Int.zero_mul] at this
      exact cancel (Nat.le_refl k) hk (dvd_of_neg this (by omega))
    have hkj : ¬ k < j := fun hlt => hu fun m => by
      have := low (m - σ) j (by omega)
      rw [coef_big k j hlt, Int.zero_mul, show m - σ + σ = m by omega] at this
      exact cancel (Nat.le_refl j) hj (dvd_of_eq this (by simp))
    refine ⟨by omega, σ, fun m => ?_⟩
    have := low m 0 (by omega)
    simpa [coef_zero] using this
  · have k1 : p - ρ ≤ k := by
      refine Classical.byContradiction fun hlt => hu fun m => ?_
      have := high (m - σ - 1) (p - ρ) (by omega) (by omega)
      rw [coef_big k (p - ρ) (by omega), Int.zero_mul, show m - σ - 1 + σ + 1 = m by omega,
        show p - ρ + ρ - p = 0 by omega, coef_zero] at this
      exact dvd_of_eq this (by omega)
    have j1 : j = p - 1 := by
      refine Classical.byContradiction fun hne => hv fun m => ?_
      have := low m (p - ρ - 1) (by omega)
      rw [coef_big j (p - ρ - 1 + ρ) (by omega), Int.zero_mul] at this
      exact cancel (by omega : p - ρ - 1 ≤ k) hk (dvd_of_neg this (by omega))
    have k2 : k = p - 1 := by
      refine Classical.byContradiction fun hne => hu fun m => ?_
      have := high (m - σ - 1) (p - 1) (by omega) (by omega)
      rw [coef_big k (p - 1) (by omega), Int.zero_mul, show m - σ - 1 + σ + 1 = m by omega] at this
      exact cancel (by omega : p - 1 + ρ - p ≤ j) hj (dvd_of_eq this (by omega))
    refine ⟨by omega, σ, fun m => ?_⟩
    have a := low m 0 (by omega)
    rw [coef_zero, Nat.zero_add, j1] at a
    have b := Int.dvd_mul_of_dvd_left (c := u (m + σ)) (coef_last hp ρ hρ)
    refine dvd_of_sub a b ?_
    rw [Int.sub_mul]; omega

/-- **Stretching by `p` multiplies the count by `p`.** -/
theorem count_stretch {p : Nat} (hp : IsPrime p) {w : Word} {T : Nat} (c : Count p w T) :
    Count p (stretch p w) (p * T) := by
  have h0 := hp.pos
  -- time `p * k + j` shows phase `j` of the `k`-th pattern
  have at_time : ∀ t, Cong p (ticks t (stretch p w)) (ticks (t % p) (stretch p (ticks (t / p) w))) := by
    intro t
    have e : t = t % p + p * (t / p) := (Nat.mod_add_div t p).symm
    conv => arg 2; rw [e, ticks_add]
    exact (ticks_stretch_mul hp w (t / p)).ticks _
  have quot : ∀ {t}, t < p * T → t / p < T := fun h => Nat.div_lt_of_lt_mul h
  refine ⟨fun t ht b => ?_, fun s t hst ht m => ?_, ?_⟩
  · exact c.colored _ (quot ht) (blank_of_phase h0 (Nat.mod_lt t h0) ((at_time t).blank b))
  · have m' := ((at_time s).symm.same.trans m).trans (at_time t).same
    obtain ⟨e, m''⟩ := same_phase hp (c.colored _ (quot (Nat.lt_trans hst ht))) (c.colored _ (quot ht))
      (Nat.mod_lt s h0) (Nat.mod_lt t h0) m'
    have hs := Nat.mod_add_div s p
    have ht' := Nat.mod_add_div t p
    have hle : s / p ≤ t / p := Nat.div_le_div_right (Nat.le_of_lt hst)
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact c.different _ _ hlt (quot ht) m''
    · rw [heq] at hs; omega
  · rcases c.done with b | ⟨s, hs, m⟩
    · exact Or.inl ((ticks_stretch_mul hp w T).symm.blank (stretch_blank b))
    · refine Or.inr ⟨p * s, Nat.mul_lt_mul_of_pos_left hs h0, ?_⟩
      exact ((ticks_stretch_mul hp w s).same.trans (stretch_same h0 m)).trans
        (ticks_stretch_mul hp w T).symm.same

theorem stretch_one (w : Word) : stretch 1 w = w := by
  funext i; unfold stretch; simp

theorem stretch_stretch (p q : Nat) (hp : 0 < p) (w : Word) :
    stretch p (stretch q w) = stretch (p * q) w := by
  funext i; unfold stretch
  by_cases a : (p : Int) ∣ i
  · obtain ⟨k, rfl⟩ := a
    rw [if_pos (Int.dvd_mul_right _ _), Int.mul_ediv_cancel_left _ (by omega)]
    push_cast
    by_cases b : (q : Int) ∣ k
    · rw [if_pos b, if_pos ((Int.mul_dvd_mul_iff_left (by omega)).2 b),
        ← Int.ediv_ediv_of_nonneg (by omega), Int.mul_ediv_cancel_left _ (by omega)]
    · rw [if_neg b, if_neg (fun d => b ((Int.mul_dvd_mul_iff_left (by omega)).1 d))]
  · rw [if_neg a, if_neg]
    intro d; push_cast at d
    exact a (Int.dvd_trans (Int.dvd_mul_right _ _) d)

/-- Powers of `p` work, for every starting necklace. -/
theorem count_stretch_pow {p : Nat} (hp : IsPrime p) {w : Word} {T : Nat} (c : Count p w T) :
    ∀ a, Count p (stretch (p ^ a) w) (p ^ a * T)
  | 0 => by simpa [stretch_one] using c
  | a + 1 => by
    have h := count_stretch hp (count_stretch_pow hp c a)
    rw [stretch_stretch p _ hp.pos] at h
    rwa [show p ^ (a + 1) = p * p ^ a by rw [Nat.pow_succ, Nat.mul_comm], Nat.mul_assoc]

/-! ## Rings of `n` beads repeat -/

theorem Beads.ticks {p n w} (h : Beads p n w) (t : Nat) : Beads p n (ticks t w) := by
  have := Cong.ticks (u := shift n w) (v := w) h t
  rwa [ticks_shift] at this

theorem Beads.many {p n w} (h : Beads p n w) (i : Int) : ∀ k : Nat, (p : Int) ∣ w (i + n * k) - w i
  | 0 => by simp
  | k + 1 => by
    refine dvd_of_add (h (i + n * k)) (Beads.many h i k) ?_
    rw [show i + (n : Int) * ((k + 1 : Nat) : Int) = i + n * k + n by push_cast; rw [Int.mul_add]; omega]
    omega

theorem Beads.mod {p n w} (h : Beads p n w) (hn : 0 < n) (i : Int) :
    ∃ r : Nat, r < n ∧ (p : Int) ∣ w i - w r := by
  obtain ⟨m, r, hr, e⟩ := place n hn i
  refine ⟨r, hr, ?_⟩
  rcases Int.lt_or_le m 0 with hm | hm
  · have := h.many i (-m).toNat
    rw [Int.toNat_of_nonneg (by omega), show i + (n : Int) * -m = r by rw [Int.mul_neg]; omega] at this
    exact dvd_of_neg this (by omega)
  · have := h.many r m.toNat
    rw [Int.toNat_of_nonneg hm, show (r : Int) + n * m = i by omega] at this
    exact this

theorem Beads.stretch {p n w} (h : Beads p n w) {q : Nat} (hq : 0 < q) : Beads p (q * n) (stretch q w) := by
  intro i; unfold Necklace.stretch; push_cast
  by_cases e : (q : Int) ∣ i
  · rw [if_pos e, if_pos (Int.dvd_add e (Int.dvd_mul_right _ _)), Int.add_mul_ediv_left _ _ (by omega)]
    exact h _
  · rw [if_neg e, if_neg (fun d => e ((Int.dvd_add_left (Int.dvd_mul_right _ _)).1 d))]
    simp

/-- Among `N + 1` values below `N`, two are equal. -/
theorem pigeonhole : ∀ (N : Nat) (f : Nat → Nat), (∀ t, t ≤ N → f t < N) →
    ∃ s t, s < t ∧ t ≤ N ∧ f s = f t
  | 0, f, h => absurd (h 0 (Nat.le_refl 0)) (by omega)
  | N + 1, f, h => by
    by_cases e : ∃ s, s ≤ N ∧ f s = f (N + 1)
    · obtain ⟨s, hs, e⟩ := e
      exact ⟨s, N + 1, by omega, Nat.le_refl _, e⟩
    · have ne : ∀ s, s ≤ N → f s ≠ f (N + 1) := fun s hs c => e ⟨s, hs, c⟩
      obtain ⟨s, t, h1, h2, h3⟩ := pigeonhole N (fun t => if f t < f (N + 1) then f t else f t - 1)
        (fun t ht => by
          have a := h t (by omega); have b := h (N + 1) (Nat.le_refl _); have c := ne t ht
          show (if f t < f (N + 1) then f t else f t - 1) < N
          split <;> omega)
      refine ⟨s, t, h1, by omega, ?_⟩
      have a := ne s (by omega); have b := ne t h2
      split at h3 <;> split at h3 <;> omega

/-- The first `k` colors, read as the digits of one number. -/
def code (p : Nat) (w : Word) : Nat → Nat
  | 0 => 0
  | k + 1 => code p w k * p + (w k % p).toNat

theorem code_lt {p : Nat} (hp : 0 < p) (w : Word) : ∀ k, code p w k < p ^ k
  | 0 => by simp [code]
  | k + 1 => by
    have h1 := code_lt hp w k
    have h2 := Int.emod_lt_of_pos (w k) (by omega : (0 : Int) < p)
    have h3 := Int.emod_nonneg (w k) (by omega : (p : Int) ≠ 0)
    have h4 : (code p w k + 1) * p ≤ p ^ k * p := Nat.mul_le_mul_right p h1
    rw [Nat.succ_mul] at h4
    simp only [code, Nat.pow_succ]
    omega

theorem code_eq {p : Nat} (hp : 0 < p) {u v : Word} : ∀ k, code p u k = code p v k →
    ∀ r : Nat, r < k → (p : Int) ∣ u r - v r
  | 0, _, r, h => by omega
  | k + 1, e, r, h => by
    have a2 := Int.emod_lt_of_pos (u k) (by omega : (0 : Int) < p)
    have a3 := Int.emod_nonneg (u k) (by omega : (p : Int) ≠ 0)
    have b2 := Int.emod_lt_of_pos (v k) (by omega : (0 : Int) < p)
    have b3 := Int.emod_nonneg (v k) (by omega : (p : Int) ≠ 0)
    simp only [code] at e
    have m := congrArg (· % p) e
    simp only [Nat.mul_add_mod_self_right] at m
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at m
    have e' : code p u k = code p v k := Nat.eq_of_mul_eq_mul_right hp (by omega)
    by_cases hr : r = k
    · subst hr
      exact dvd_of_sub (a := u r - u r % p) (b := v r - v r % p) Int.dvd_self_sub_emod
        Int.dvd_self_sub_emod (by omega)
    · exact code_eq hp k e' r (by omega)

/-- Every ring of beads has a count. -/
theorem exists_count {p n : Nat} (hp : 0 < p) (hn : 0 < n) {w : Word} (h : Beads p n w) :
    ∃ T, Count p w T := by
  let Stop : Nat → Prop := fun t => Blank p (ticks t w) ∨ ∃ s, s < t ∧ Same p (ticks s w) (ticks t w)
  have some_stop : ∃ t, Stop t := by
    obtain ⟨s, t, h1, _, h3⟩ := pigeonhole (p ^ n) (fun t => code p (ticks t w) n)
      (fun t _ => code_lt hp _ n)
    refine ⟨t, Or.inr ⟨s, h1, Cong.same fun i => ?_⟩⟩
    obtain ⟨r, hr, a⟩ := (h.ticks s).mod hn i
    -- both patterns repeat every `n`, so compare them at the same small place
    obtain ⟨m, r', hr', e⟩ := place n hn i
    have back : ∀ {x : Word}, Beads p n x → (p : Int) ∣ x i - x r' := by
      intro x hx
      rcases Int.lt_or_le m 0 with hm | hm
      · have := hx.many i (-m).toNat
        rw [Int.toNat_of_nonneg (by omega), show i + (n : Int) * -m = r' by rw [Int.mul_neg]; omega] at this
        exact dvd_of_neg this (by omega)
      · have := hx.many r' m.toNat
        rw [Int.toNat_of_nonneg hm, show (r' : Int) + n * m = i by omega] at this
        exact this
    have c1 := back (h.ticks s)
    have c2 := back (h.ticks t)
    have c3 := code_eq hp n h3 r' hr'
    exact dvd_of_add (Int.dvd_sub c1 c2) c3 (by omega)
  -- the first stopping time is the count
  have least : ∀ t, Stop t → ∃ T, Stop T ∧ ∀ t', t' < T → ¬ Stop t' := by
    intro t
    induction t using Nat.strongRecOn with
    | _ t ih =>
      intro ht
      by_cases e : ∃ t', t' < t ∧ Stop t'
      · obtain ⟨t', h1, h2⟩ := e; exact ih t' h1 h2
      · exact ⟨t, ht, fun t' h1 h2 => e ⟨t', h1, h2⟩⟩
  obtain ⟨t, ht⟩ := some_stop
  obtain ⟨T, h1, h2⟩ := least t ht
  exact ⟨T, fun t ht b => h2 t ht (Or.inl b), fun s t hs ht m => h2 t ht (Or.inr ⟨s, hs, m⟩), h1⟩

/-! ## No other stretch works -/

/-- `q` multiplies every count: the property in the theorem. -/
def Works (p q : Nat) : Prop := ∀ (n : Nat) (w : Word) (T : Nat), 0 < n → Beads p n w →
  Count p w T → Count p (stretch q w) (q * T)

/-- When `p` does not divide the number of beads, a difference pattern that ticks to white was
already white. -/
theorem no_loss {p N : Nat} (hp : IsPrime p) (hN : 0 < N) (hpN : ¬ p ∣ N) {y : Word} (hy : Beads p N y)
    (b : Blank p (tick (tick y))) : Blank p (tick y) := by
  have flat : ∀ k : Nat, (p : Int) ∣ tick y k - tick y 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine dvd_of_add (b (k + 1)) ih ?_
      have e : tick (tick y) (k + 1) = tick y (k + 1) - tick y (k + 1 - 1) := rfl
      rw [e, show (k : Int) + 1 - 1 = k by omega]; push_cast; omega
  have line : ∀ k : Nat, (p : Int) ∣ y k - y 0 - k * tick y 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine dvd_of_add ih (flat (k + 1)) ?_
      have e : tick y ((k + 1 : Nat) : Int) = y ((k + 1 : Nat) : Int) - y k := by
        show y _ - y (_ - 1) = _
        rw [show ((k + 1 : Nat) : Int) - 1 = k by push_cast; omega]
      rw [e]; push_cast; rw [Int.add_mul]; omega
  have zero : (p : Int) ∣ tick y 0 := by
    have h1 := line N
    have h2 := hy 0
    rw [Int.zero_add] at h2
    have h3 : (p : Int) ∣ (N : Int) * tick y 0 := dvd_of_sub h2 h1 (by omega)
    rcases hp.dvd_mul h3 with d | d
    · exact absurd (Int.ofNat_dvd.1 d) hpN
    · exact d
  intro i
  obtain ⟨r, _, h1⟩ := (Beads.ticks hy 1).mod hN i
  exact dvd_of_add (dvd_of_add h1 (flat r) rfl) zero (by simp only [ticks]; omega)

theorem no_loss_same {p N : Nat} (hp : IsPrime p) (hN : 0 < N) (hpN : ¬ p ∣ N) {y z : Word}
    (hy : Beads p N y) (hz : Beads p N z) (h : Same p (tick (tick y)) (tick (tick z))) :
    Same p (tick y) (tick z) := by
  obtain ⟨s, h⟩ := h
  have lin : ∀ i, tick (fun i => y (i + s) - z i) i = tick y (i + s) - tick z i := by
    intro i; simp only [tick]; rw [show i - 1 + s = i + s - 1 by omega]; omega
  have b := no_loss hp hN hpN (y := fun i => y (i + s) - z i)
    (fun i => dvd_of_sub (hy (i + s)) (hz i) (by
      show y (i + N + s) - z (i + N) - (y (i + s) - z i) = _
      rw [show i + (N : Int) + s = i + s + N by omega]; omega))
    (fun i => dvd_of_eq (h i) (by
      show tick _ i - tick _ (i - 1) = tick y (i + s) - tick y (i + s - 1) - (tick z i - tick z (i - 1))
      rw [lin, lin, show i - 1 + s = i + s - 1 by omega]; omega))
  exact ⟨s, fun i => dvd_of_eq (b i) (lin i).symm⟩

/-- `N` beads, one of them colored. -/
def bead (N : Nat) : Word := stretch N fun _ => 1

theorem bead_beads (p N : Nat) (h : 0 < N) : Beads p N (bead N) := by
  have := Beads.stretch (p := p) (n := 1) (w := fun _ => 1) (fun i => by simp) h
  rwa [Nat.mul_one] at this

theorem bead_zero (N : Nat) : bead N 0 = 1 := by simp [bead, stretch]
theorem bead_small {N k : Nat} (h0 : 0 < k) (h : k < N) : bead N k = 0 := by
  unfold bead stretch; rw [if_neg (not_dvd_small h0 h)]
theorem bead_top (N : Nat) : bead N N = 1 := by simp [bead, stretch]

theorem not_dvd_one {p : Nat} (hp : IsPrime p) : ¬ (p : Int) ∣ 1 := by
  intro d; have := hp.1; have := Int.le_of_dvd (by omega) d; omega

/-- A single colored bead is not a difference pattern. -/
theorem bead_not_tick {p N : Nat} (hp : IsPrime p) (hN : 0 < N) {y : Word} (hy : Beads p N y) :
    ¬ Cong p (tick y) (bead N) := by
  intro h
  have flat : ∀ k : Nat, k < N → (p : Int) ∣ y k - y 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have a := h ((k + 1 : Nat) : Int)
      rw [bead_small (Nat.succ_pos k) hk] at a
      refine dvd_of_add a (ih (by omega)) ?_
      show _ = y _ - y (_ - 1) - 0 + _
      rw [show ((k + 1 : Nat) : Int) - 1 = k by push_cast; omega]; omega
  have a := h N
  rw [bead_top] at a
  have b := flat (N - 1) (by omega)
  have c := hy 0
  rw [Int.zero_add] at c
  refine not_dvd_one hp (dvd_of_sub (dvd_of_sub c b rfl) a ?_)
  show _ = _ - (y N - y (N - 1) - 1)
  rw [show ((N - 1 : Nat) : Int) = N - 1 by omega]; omega

/-- One colored bead among `N`: after the start, its necklaces run round a single cycle. -/
theorem bead_cycle {p N T : Nat} (hp : IsPrime p) (hN : 1 < N) (hpN : ¬ p ∣ N) (c : Count p (bead N) T) :
    2 ≤ T ∧ Same p (ticks 1 (bead N)) (ticks T (bead N)) := by
  have hb := bead_beads p N (by omega)
  have start : ¬ Blank p (bead N) := fun b => not_dvd_one hp (by have := b 0; rwa [bead_zero] at this)
  have one : ¬ Blank p (ticks 1 (bead N)) := fun b => by
    have h1 := b 1
    have e : ticks 1 (bead N) 1 = bead N ((1 : Nat) : Int) - bead N 0 := rfl
    rw [e, bead_small (by omega) hN, bead_zero] at h1
    exact not_dvd_one hp (dvd_of_neg h1 (by omega))
  match T, c with
  | 0, c =>
    rcases c.done with b | ⟨s, hs, _⟩
    · exact absurd b start
    · omega
  | T + 1, c =>
    have live : ¬ Blank p (ticks (T + 1) (bead N)) := by
      match T, c with
      | 0, _ => exact one
      | T + 1, c =>
        exact fun b => c.colored (T + 1) (by omega) (no_loss hp (by omega) hpN (hb.ticks T) b)
    rcases c.done with b | ⟨s, hs, m⟩
    · exact absurd b live
    · match s with
      | 0 =>
        exfalso
        obtain ⟨σ, m⟩ := m.symm
        refine bead_not_tick (N := N) hp (by omega) (y := shift σ (ticks T (bead N))) (fun i => ?_) ?_
        · have := hb.ticks T (i + σ)
          rwa [show i + σ + (N : Int) = i + N + σ by omega] at this
        · rw [tick_shift]; exact m
      | 1 => exact ⟨by omega, m⟩
      | s + 2 =>
        exfalso
        match T with
        | 0 => omega
        | T + 1 =>
          exact c.different (s + 1) (T + 1) (by omega) (by omega)
            (no_loss_same hp (by omega) hpN (hb.ticks s) (hb.ticks T) m)

/-- Sums of turned copies of `u`: `[(c, k), ...]` stands for `c * u (i - k) + ...`. -/
def combo : List (Int × Int) → Word → Word
  | [], _ => fun _ => 0
  | (c, k) :: l, u => fun i => c * u (i - k) + combo l u i

theorem combo_tick (u : Word) : ∀ l, tick (combo l u) = combo l (tick u)
  | [] => by funext i; simp [tick, combo]
  | (c, k) :: l => by
    funext i
    have h := congrFun (combo_tick u l) i
    simp only [tick, combo] at h ⊢
    rw [show i - 1 - k = i - k - 1 by omega, Int.mul_sub]; omega

theorem combo_ticks (u : Word) (l) : ∀ t, ticks t (combo l u) = combo l (ticks t u)
  | 0 => rfl
  | t + 1 => by simp only [ticks]; rw [combo_ticks u l t, combo_tick]

theorem combo_same {p : Nat} {x y : Word} {s : Int} (h : ∀ i, (p : Int) ∣ x (i + s) - y i) : ∀ l i,
    (p : Int) ∣ combo l x (i + s) - combo l y i
  | [], i => by simp [combo]
  | (c, k) :: l, i => by
    refine dvd_of_add (Int.dvd_mul_of_dvd_right (b := c) (h (i - k))) (combo_same h l i) ?_
    simp only [combo]
    rw [show i + s - k = i - k + s by omega, Int.mul_sub]; omega

theorem combo_beads {p n : Nat} {u : Word} (h : Beads p n u) (l) : Beads p n (combo l u) :=
  combo_same (s := (n : Int)) h l

theorem combo_stretch {d : Nat} (hd : 0 < d) (u : Word) : ∀ l,
    stretch d (combo l u) = combo (l.map fun x => (x.1, d * x.2)) (stretch d u)
  | [] => by funext i; simp [combo, stretch]
  | (c, k) :: l => by
    funext i
    have h := congrFun (combo_stretch hd u l) i
    simp only [combo, List.map, stretch] at h ⊢
    rw [← h]
    by_cases e : (d : Int) ∣ i
    · rw [if_pos e, if_pos e, if_pos (Int.dvd_sub e (Int.dvd_mul_right _ _))]
      rw [show i - (d : Int) * k = i + d * (-k) by rw [Int.mul_neg]; omega,
        Int.add_mul_ediv_left _ _ (by omega), show i / (d : Int) + -k = i / d - k by omega]
    · rw [if_neg e, if_neg e, if_neg]
      · simp
      · intro x
        exact e (dvd_of_add x (Int.dvd_mul_right d k) (by omega))

/-- **The obstruction.** Take `m > 1` and a combination `w` of copies of the single bead of
length `m` that one tick merely turns by one place. If stretching by `d` worked, the stretched
`w` would run through a cycle of `d` necklaces, while the stretched bead would visit a multiple
of `d`; the first cycle divides one less than that multiple, so `d = 1`. -/
theorem obstruction {p d m : Nat} (hp : IsPrime p) (hd : 0 < d) (hm : 1 < m) (hdm : ¬ p ∣ d * m)
    (l : List (Int × Int)) (turn : Cong p (tick (combo l (bead m))) (shift 1 (combo l (bead m))))
    (live : ¬ Blank p (combo l (bead m))) (works : Works p d) : d = 1 := by
  have hN : 1 < d * m := Nat.lt_of_lt_of_le hm (Nat.le_mul_of_pos_left m hd)
  have hN0 : 0 < d * m := by omega
  have bm := bead_beads p m (by omega)
  have bw := combo_beads bm l
  -- the stretched bead
  obtain ⟨Tm, cm⟩ := exists_count hp.pos (by omega : 0 < m) bm
  have cN := works m _ Tm (by omega) bm cm
  have eN : stretch d (bead m) = bead (d * m) := stretch_stretch d m hd _
  rw [eN] at cN
  obtain ⟨hT, cyc⟩ := bead_cycle hp hN hdm cN
  generalize hTe : d * Tm = T at cN hT cyc
  -- the stretched `w`, which one tick used to turn
  have one : Count p (combo l (bead m)) 1 := by
    refine ⟨fun t ht b => live ?_, fun s t _ _ => by omega, Or.inr ⟨0, by omega, 1, fun i => ?_⟩⟩
    · have : t = 0 := by omega
      subst this; exact b
    · exact dvd_of_neg (turn i) (by simp only [ticks, shift]; omega)
  have cv := works m _ 1 (by omega) bw one
  rw [Nat.mul_one] at cv
  generalize hv : stretch d (combo l (bead m)) = v at cv
  have ev : v = combo (l.map fun x => (x.1, (d : Int) * x.2)) (bead (d * m)) := by
    rw [← hv, combo_stretch hd, eN]
  have bv : Beads p (d * m) v := by rw [← hv]; exact bw.stretch hd
  -- `v` is a difference pattern
  obtain ⟨y, by', vy⟩ : ∃ y, Beads p (d * m) y ∧ Cong p v (tick y) := by
    refine ⟨fun i => combo l (bead m) (i / d - 1), fun i => ?_, fun i => ?_⟩
    · show (p : Int) ∣ combo l (bead m) ((i + ((d * m : Nat) : Int)) / d - 1) - _
      push_cast
      rw [Int.add_mul_ediv_left _ _ (by omega : (d : Int) ≠ 0),
        show i / (d : Int) + m - 1 = i / d - 1 + m by omega]
      exact bw _
    · obtain ⟨e, r, hr, rfl⟩ := place d hd i
      have q1 : ((d : Int) * e + r) / d = e := by
        rw [Int.add_comm, Int.add_mul_ediv_left _ _ (by omega : (d : Int) ≠ 0),
          Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega
      rw [← hv, stretch_at hd _ e hr]
      show (p : Int) ∣ _ - (combo l (bead m) (((d : Int) * e + r) / d - 1) -
        combo l (bead m) (((d : Int) * e + r - 1) / d - 1))
      rw [q1]
      match r with
      | 0 =>
        have q2 : ((d : Int) * e + ((0 : Nat) : Int) - 1) / d = e - 1 := by
          rw [show (d : Int) * e + ((0 : Nat) : Int) - 1 = (d - 1) + d * (e - 1) by
              rw [Int.mul_sub]; omega,
            Int.add_mul_ediv_left _ _ (by omega : (d : Int) ≠ 0),
            Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega
        rw [q2, if_pos rfl]
        have := turn (e - 1)
        simp only [tick, shift] at this
        rw [show e - 1 + 1 = e by omega] at this
        exact dvd_of_neg this (by omega)
      | r + 1 =>
        have q2 : ((d : Int) * e + ((r + 1 : Nat) : Int) - 1) / d = e := by
          rw [show (d : Int) * e + ((r + 1 : Nat) : Int) - 1 = r + d * e by push_cast; omega,
            Int.add_mul_ediv_left _ _ (by omega : (d : Int) ≠ 0),
            Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega
        rw [q2, if_neg (Nat.succ_ne_zero r)]
        simp
  -- `T - 1` ticks turn `v` into itself
  have ret : Same p v (ticks (T - 1) v) := by
    obtain ⟨s, h⟩ := cyc
    have h1 : Same p (ticks 1 v) (ticks T v) := by
      rw [ev, combo_ticks, combo_ticks]; exact ⟨s, combo_same h _⟩
    obtain ⟨T, rfl⟩ : ∃ T', T = T' + 2 := ⟨T - 2, by omega⟩
    have h2 : Same p (tick (tick y)) (tick (tick (ticks T v))) :=
      (vy.symm.tick.same).trans h1
    exact vy.same.trans (no_loss_same hp hN0 hdm by' (bv.ticks T) h2)
  -- and so do `d` ticks
  have v0 : ¬ Blank p v := cv.colored 0 hd
  have hL : d ≤ T - 1 := by
    refine Classical.byContradiction fun h => ?_
    exact cv.different 0 (T - 1) (by omega) (by omega) ret
  have loop : Same p v (ticks d v) := by
    rcases cv.done with b | ⟨s, hs, m'⟩
    · have : Blank p (ticks (T - 1) v) := by
        rw [show T - 1 = (T - 1 - d) + d by omega, ticks_add]; exact b.ticks _
      exact absurd (ret.symm.blank this) v0
    · match s with
      | 0 => exact m'
      | s + 1 =>
        exfalso
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have hd' : s < d' := by omega
        -- pull both sides back one tick; both are difference patterns
        have diff : ∀ t, ∃ z, Beads p ((d' + 1) * m) z ∧ Cong p (ticks t v) (tick z) := by
          intro t
          match t with
          | 0 => exact ⟨y, by', vy⟩
          | t + 1 => exact ⟨ticks t v, bv.ticks t, Cong.rfl'⟩
        obtain ⟨z1, b1, c1⟩ := diff s
        obtain ⟨z2, b2, c2⟩ := diff d'
        have h := no_loss_same hp hN0 hdm b1 b2 ((c1.tick.symm.same.trans m').trans c2.tick.same)
        exact cv.different s d' hd' (by omega) ((c1.same.trans h).trans c2.symm.same)
  have loops : ∀ k, Same p v (ticks (d * k) v) := by
    intro k
    induction k with
    | zero => exact Same.rfl'
    | succ k ih =>
      have := loop.ticks (d * k)
      rw [← ticks_add] at this
      rw [Nat.mul_succ]
      exact ih.trans this
  have rest : (T - 1) % d = 0 := by
    refine Classical.byContradiction fun h => ?_
    have hlt := Nat.mod_lt (T - 1) hd
    have a := (loops ((T - 1) / d)).ticks ((T - 1) % d)
    rw [← ticks_add, Nat.mod_add_div] at a
    exact cv.different 0 ((T - 1) % d) (by omega) hlt (ret.trans a.symm)
  -- `d` divides both `T` and `T - 1`
  have d1 : d ∣ T := ⟨Tm, hTe.symm⟩
  have d2 : d ∣ T - 1 := Nat.dvd_of_mod_eq_zero rest
  have d3 : d ∣ 1 := by
    have := Nat.dvd_sub d1 d2
    rwa [show T - (T - 1) = 1 by omega] at this
  exact Nat.dvd_one.1 d3

/-- A stretch prime to `p` that works is 1. -/
theorem works_coprime {p d : Nat} (hp : IsPrime p) (hd : 0 < d) (hpd : ¬ p ∣ d) (works : Works p d) :
    d = 1 := by
  have free : ∀ m, ¬ p ∣ m → ¬ p ∣ d * m := fun m hm h => (hp.dvd_mul_nat h).elim hpd hm
  by_cases h2 : p = 2
  · subst h2
    refine obstruction hp hd (m := 3) (by omega) (free 3 (by omega)) [(1, 1), (1, 2)] ?_ ?_ works
    · intro i; simp only [tick, shift, combo, bead, stretch]
      repeat' split
      all_goals omega
    · intro b; have := b 1
      simp only [combo, bead, stretch] at this
      revert this; decide
  · by_cases h3 : p = 3
    · subst h3
      refine obstruction hp hd (m := 2) (by omega) (free 2 (by omega)) [(1, 0), (-1, 1)] ?_ ?_ works
      · intro i; simp only [tick, shift, combo, bead, stretch]
        repeat' split
        all_goals omega
      · intro b; have := b 0
        simp only [combo, bead, stretch] at this
        revert this; decide
    · have h6 : ¬ p ∣ 6 := by
        intro h
        have := Nat.le_of_dvd (by omega) h
        have := hp.1
        have h4 : p ≠ 4 := by rintro rfl; have := hp.2 2 (by omega); omega
        have h6 : p ≠ 6 := by rintro rfl; have := hp.2 2 (by omega); omega
        have : p = 5 := by omega
        subst this; omega
      refine obstruction hp hd (m := 6) (by omega) (free 6 h6) [(1, 1), (1, 2), (-1, 4), (-1, 5)] ?_ ?_ works
      · intro i
        refine dvd_of_eq (Int.dvd_zero (p : Int)) ?_
        have h : bead 6 (i - 6) = bead 6 i := by
          simp only [bead, stretch]
          repeat' split
          all_goals omega
        simp only [tick, shift, combo]
        rw [show i - 1 - 1 = i - 2 by omega, show i - 1 - 2 = i - 3 by omega,
          show i - 1 - 4 = i - 5 by omega, show i - 1 - 5 = i - 6 by omega, h,
          show i + 1 - 1 = i by omega, show i + 1 - 2 = i - 1 by omega,
          show i + 1 - 4 = i - 3 by omega, show i + 1 - 5 = i - 4 by omega]
        omega
      · intro b; have := b 1
        have e : combo [(1, 1), (1, 2), (-1, 4), (-1, 5)] (bead 6) 1 = 1 := by decide
        rw [e] at this
        exact not_dvd_one hp this

/-- **Katrina's Necklace.** With a prime number `p` of colors, putting `q - 1` white beads after
every bead multiplies the number of different necklaces seen (not counting the all-white one) by
`q`, for every starting necklace, exactly when `q` is a power of `p`. -/
theorem necklace {p q : Nat} (hp : IsPrime p) (hq : 0 < q) :
    (∀ (n : Nat) (w : Word) (T : Nat), 0 < n → Beads p n w → Count p w T →
      Count p (stretch q w) (q * T)) ↔ ∃ a, q = p ^ a := by
  constructor
  · intro works
    -- write `q = p ^ a * d` with `d` prime to `p`
    have factor : ∀ q, 0 < q → ∃ a d, q = p ^ a * d ∧ 0 < d ∧ ¬ p ∣ d := by
      intro q
      induction q using Nat.strongRecOn with
      | _ q ih =>
        intro hq
        by_cases h : p ∣ q
        · obtain ⟨k, rfl⟩ := h
          have hk : 0 < k := Nat.pos_of_mul_pos_left hq
          have : k < p * k := by have := Nat.mul_le_mul_right k hp.1; omega
          obtain ⟨a, d, e, h1, h2⟩ := ih k this hk
          exact ⟨a + 1, d, by rw [Nat.pow_succ, Nat.mul_comm (p ^ a) p, Nat.mul_assoc, ← e], h1, h2⟩
        · exact ⟨0, q, by simp, hq, h⟩
    obtain ⟨a, d, rfl, hd, hpd⟩ := factor q hq
    have pa : 0 < p ^ a := Nat.pow_pos hp.pos
    have works' : Works p d := by
      intro n w T hn hw c
      obtain ⟨T', c'⟩ := exists_count hp.pos (Nat.mul_pos hd hn) (hw.stretch hd)
      have h1 := count_stretch_pow hp c' a
      rw [stretch_stretch _ _ pa] at h1
      have h2 := h1.unique (works n w T hn hw c)
      rw [Nat.mul_assoc] at h2
      rw [← Nat.eq_of_mul_eq_mul_left pa h2]
      exact c'
    exact ⟨a, by rw [works_coprime hp hd hpd works', Nat.mul_one]⟩
  · rintro ⟨a, rfl⟩ n w T _ _ c
    exact count_stretch_pow hp c a

/-! ## Any number of colors -/

/-- With `c * p` colors, the patterns that use only multiples of `c` behave like `p` colors. -/
theorem scale_ticks (c : Int) (w : Word) : ∀ t, ticks t (fun i => c * w i) = fun i => c * ticks t w i
  | 0 => rfl
  | t + 1 => by
    simp only [ticks]; rw [scale_ticks c w t]; funext i; simp only [tick]; rw [Int.mul_sub]

theorem scale_dvd {c p : Nat} (hc : 0 < c) (x : Int) : ((c * p : Nat) : Int) ∣ c * x ↔ (p : Int) ∣ x := by
  push_cast; exact Int.mul_dvd_mul_iff_left (by omega)

theorem scale_blank {c p : Nat} (hc : 0 < c) (u : Word) :
    Blank (c * p) (fun i => c * u i) ↔ Blank p u := by
  constructor <;> intro h i
  · exact (scale_dvd hc _).1 (h i)
  · exact (scale_dvd hc _).2 (h i)

theorem scale_same {c p : Nat} (hc : 0 < c) (u v : Word) :
    Same (c * p) (fun i => c * u i) (fun i => c * v i) ↔ Same p u v := by
  constructor <;> rintro ⟨s, h⟩ <;> refine ⟨s, fun i => ?_⟩
  · have := h i; rw [← Int.mul_sub] at this; exact (scale_dvd hc _).1 this
  · show _ ∣ (c : Int) * _ - c * _
    rw [← Int.mul_sub]; exact (scale_dvd hc _).2 (h i)

theorem scale_count {c p : Nat} (hc : 0 < c) {w : Word} {T : Nat} :
    Count (c * p) (fun i => c * w i) T ↔ Count p w T := by
  constructor <;> rintro ⟨h1, h2, h3⟩
  · simp only [scale_ticks, scale_blank hc, scale_same hc] at h1 h2 h3; exact ⟨h1, h2, h3⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [scale_ticks, scale_blank hc, scale_same hc] <;> assumption

theorem scale_works {c p q : Nat} (hc : 0 < c) (h : Works (c * p) q) : Works p q := by
  intro n w T hn hw k
  have e : stretch q (fun i => (c : Int) * w i) = fun i => c * stretch q w i := by
    funext i; unfold stretch; split <;> simp
  have := h n (fun i => c * w i) T hn
    (fun i => by
      show _ ∣ (c : Int) * _ - c * _
      rw [← Int.mul_sub]; exact (scale_dvd hc _).2 (hw i)) ((scale_count hc).2 k)
  rw [e] at this
  exact (scale_count hc).1 this

/-- A prime divides every inner coefficient of `(1 - x) ^ (p ^ a)`. -/
theorem coef_pow {p a : Nat} (hp : IsPrime p) {r : Nat} (h0 : 0 < r) (h : r < p ^ a) :
    (p : Int) ∣ coef (p ^ a) r := by
  refine Classical.byContradiction fun nd => ?_
  obtain ⟨j, hj⟩ : ∃ j, p ^ a = j + 1 := ⟨p ^ a - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have e := coef_absorb j r
  have d : ((p ^ a : Nat) : Int) ∣ ((r + 1 : Nat) : Int) * coef (p ^ a) (r + 1) := by
    rw [hj]; push_cast; rw [e]; exact dvd_of_neg (Int.dvd_mul_right _ _) rfl
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast] at d
  have g : Nat.gcd p (coef (p ^ a) (r + 1)).natAbs = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p _) with g | g
    · exact g
    · have h1 := Nat.gcd_dvd_right p (coef (p ^ a) (r + 1)).natAbs
      rw [g] at h1
      exact absurd (Int.ofNat_dvd_left.2 h1) nd
  have := Nat.le_of_dvd h0 (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left a g) d)
  omega

theorem coef_pow_last {p a : Nat} (hp : IsPrime p) : ∀ r, r < p ^ a → (p : Int) ∣ coef (p ^ a - 1) r - 1
  | 0, _ => by simp [coef_zero]
  | r + 1, h => by
    have h1 := coef_pow_last (a := a) hp r (by omega)
    have h2 := coef_pow (a := a) hp (Nat.succ_pos r) h
    have e : coef (p ^ a) (r + 1) = coef (p ^ a - 1) (r + 1) - coef (p ^ a - 1) r := by
      conv => lhs; rw [show p ^ a = p ^ a - 1 + 1 by omega]
      rfl
    exact dvd_of_add h2 h1 (by rw [Nat.succ_eq_add_one, e]; omega)

/-- The single bead of length `q` after `q` ticks. -/
theorem bead_after {q : Nat} (hq : 0 < q) (m : Int) (r : Nat) (hr : r < q) :
    ticks q (bead q) (q * m + r) = if r = 0 then 1 - coef (q - 1) (q - 1) else coef q r := by
  have e : ticks q (bead q) (q * m + r) =
      ticks (q - 1) (bead q) (q * m + r) - ticks (q - 1) (bead q) (q * m + r - 1) := by
    conv => lhs; rw [show q = q - 1 + 1 by omega]
    simp only [ticks, tick]
    rw [show q - 1 + 1 = q by omega]
  rw [e, bead, ticks_stretch hq _ (q - 1) (by omega) m r hr, Int.mul_one]
  match r with
  | 0 =>
    rw [show (q : Int) * m + ((0 : Nat) : Int) - 1 = q * (m - 1) + ((q - 1 : Nat) : Int) by
      rw [Int.mul_sub]; omega, ticks_stretch hq _ (q - 1) (by omega) (m - 1) (q - 1) (by omega), coef_zero]
    simp
  | r + 1 =>
    rw [show (q : Int) * m + ((r + 1 : Nat) : Int) - 1 = q * m + (r : Int) by push_cast; omega,
      ticks_stretch hq _ (q - 1) (by omega) m r (by omega), Int.mul_one, if_neg (Nat.succ_ne_zero r)]
    have : coef q (r + 1) = coef (q - 1) (r + 1) - coef (q - 1) r := by
      conv => lhs; rw [show q = q - 1 + 1 by omega]
      rfl
    exact this.symm

/-- Any pattern that repeats exactly every `q` places is a combination of turned single beads. -/
theorem as_combo {q : Nat} (hq : 0 < q) (x : Word) (hx : ∀ (m : Int) (r : Nat), r < q → x (q * m + r) = x r) :
    x = combo ((List.range q).map fun r : Nat => (x (r : Int), (r : Int))) (bead q) := by
  have key : ∀ (l : List Nat), l.Nodup → (∀ r ∈ l, r < q) → ∀ (m : Int) (r : Nat), r < q →
      combo (l.map fun r : Nat => (x (r : Int), (r : Int))) (bead q) (q * m + r) = if r ∈ l then x r else 0 := by
    intro l
    induction l with
    | nil => intro _ _ m r _; simp [combo]
    | cons k l ih =>
      intro nd hl m r hr
      have hk := hl k List.mem_cons_self
      rw [List.nodup_cons] at nd
      simp only [List.map, combo]
      rw [ih nd.2 (fun r hr => hl r (List.mem_cons_of_mem _ hr)) m r hr]
      by_cases e : r = k
      · subst e
        rw [show (q : Int) * m + r - r = q * m + ((0 : Nat) : Int) by omega, bead, stretch_at hq _ m hq]
        simp [nd.1]
      · have z : bead q (q * m + r - k) = 0 := by
          rcases Nat.lt_or_gt_of_ne e with h | h
          · rw [show (q : Int) * m + r - k = q * (m - 1) + ((q + r - k : Nat) : Int) by
              rw [Int.mul_sub]; omega, bead, stretch_at hq _ _ (by omega), if_neg (by omega)]
          · rw [show (q : Int) * m + r - k = q * m + ((r - k : Nat) : Int) by omega, bead,
              stretch_at hq _ _ (by omega), if_neg (by omega)]
        rw [z]; simp [List.mem_cons, e]
  funext i
  obtain ⟨m, r, hr, rfl⟩ := place q hq i
  rw [key _ List.nodup_range (fun r hr => List.mem_range.1 hr) m r hr, if_pos (List.mem_range.2 hr), hx m r hr]

theorem combo_dvd {p : Nat} {u : Word} (hu : Blank p u) : ∀ l : List (Int × Int), (∀ x ∈ l, (p : Int) ∣ x.1) →
    Blank (p * p) (combo l u)
  | [], _, i => by simp [combo]
  | (c, k) :: l, h, i => by
    have a : ((p * p : Nat) : Int) ∣ c * u (i - k) := by
      push_cast; exact Int.mul_dvd_mul (h (c, k) List.mem_cons_self) (hu _)
    exact dvd_of_add a (combo_dvd hu l (fun x hx => h x (List.mem_cons_of_mem _ hx)) i) rfl

/-- With `p * p` colors no power of `p` works except 1. -/
theorem no_square {p a : Nat} (hp : IsPrime p) (works : Works (p * p) (p ^ a)) : a = 0 := by
  refine Classical.byContradiction fun ha => ?_
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hpp : 0 < p ^ a := Nat.pow_pos hp.pos
  generalize hq : p ^ (a + 1) = q at works
  have q1 : q = p * p ^ a := by rw [← hq, Nat.pow_succ, Nat.mul_comm]
  have q0 : 0 < q := by rw [q1]; exact Nat.mul_pos hp.pos hpp
  have small : p ^ a < q := by have := Nat.mul_le_mul_right (p ^ a) hp.1; omega
  -- a ring with one bead has count 1
  have one : Count (p * p) (fun _ => 1) 1 := by
    refine ⟨fun t ht b => ?_, fun s t _ _ => by omega, Or.inl fun i => by simp [ticks, tick]⟩
    have : t = 0 := by omega
    subst this
    have h := b 0
    simp only [ticks] at h
    push_cast at h
    exact not_dvd_one hp (Int.dvd_trans (Int.dvd_mul_right _ _) h)
  have c := works 1 _ 1 (by omega) (fun i => by simp) one
  rw [Nat.mul_one] at c
  change Count (p * p) (bead q) q at c
  -- after `q` ticks everything is divisible by `p` ...
  have low : Blank p (ticks q (bead q)) := by
    intro i
    obtain ⟨m, r, hr, rfl⟩ := place q q0 i
    rw [bead_after q0 m r hr]
    split
    · exact dvd_of_neg (hq ▸ coef_pow_last hp (p ^ (a + 1) - 1) (by omega)) (by omega)
    · exact hq ▸ coef_pow hp (by omega) (by omega)
  -- ... so after `2 q` ticks everything is divisible by `p * p` ...
  have gone : Blank (p * p) (ticks (q + q) (bead q)) := by
    have e := as_combo q0 (ticks q (bead q)) (fun m r hr => by
      have := bead_after q0 0 r hr
      rw [Int.mul_zero, Int.zero_add] at this
      rw [bead_after q0 m r hr, this])
    rw [ticks_add, e, combo_ticks]
    refine combo_dvd low _ fun x hx => ?_
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
    exact low r
  -- ... but after `q` ticks it is not
  have alive : ¬ Blank (p * p) (ticks q (bead q)) := by
    intro b
    have h := b (q * 0 + (p ^ a : Nat))
    rw [bead_after q0 0 _ small, if_neg (by omega)] at h
    obtain ⟨j, hj⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, p ^ a = r + 1 := ⟨p ^ a - 1, by omega⟩
    have e := coef_absorb j r
    have e1 : ((p ^ a : Nat) : Int) * coef q (p ^ a) = ((p ^ a : Nat) : Int) * -(p * coef (q - 1) (p ^ a - 1)) := by
      rw [hr, hj, Nat.add_sub_cancel, Nat.add_sub_cancel]
      have e2 : ((j : Int) + 1) = p * ((r : Int) + 1) := by
        have : ((j + 1 : Nat) : Int) = ((p * (r + 1) : Nat) : Int) := by rw [← hj, ← hr, q1]
        push_cast at this; exact this
      push_cast
      rw [e, e2, Int.mul_neg, Int.mul_comm (p : Int) ((r : Int) + 1), Int.mul_assoc]
    have e3 := Int.eq_of_mul_eq_mul_left (by omega : ((p ^ a : Nat) : Int) ≠ 0) e1
    rw [e3] at h
    push_cast at h
    have h' := (Int.mul_dvd_mul_iff_left (by have := hp.pos; omega : (p : Int) ≠ 0)).1
      (dvd_of_neg h (by omega) : (p : Int) * p ∣ p * coef (q - 1) (p ^ a - 1))
    have l : (p : Int) ∣ coef (q - 1) (p ^ a - 1) - 1 := hq ▸ coef_pow_last hp (p ^ a - 1) (by omega)
    exact not_dvd_one hp (dvd_of_sub h' l (by omega))
  rcases c.done with b | ⟨s, hs, m⟩
  · exact alive b
  · -- a repeat would go round forever and never turn white
    have loops : ∀ k, Same (p * p) (ticks s (bead q)) (ticks (s + (q - s) * k) (bead q)) := by
      intro k
      induction k with
      | zero => exact Same.rfl'
      | succ k ih =>
        have := m.ticks ((q - s) * k)
        rw [← ticks_add, ← ticks_add] at this
        rw [Nat.add_comm s]
        rw [show (q - s) * (k + 1) + s = (q - s) * k + q by rw [Nat.mul_succ]; omega]
        rw [Nat.add_comm s] at ih
        exact ih.trans this
    have big : q + q ≤ s + (q - s) * (q + q) := by
      have := Nat.mul_le_mul_right (q + q) (by omega : 1 ≤ q - s); omega
    have b : Blank (p * p) (ticks (s + (q - s) * (q + q)) (bead q)) := by
      rw [show s + (q - s) * (q + q) = (s + (q - s) * (q + q) - (q + q)) + (q + q) by omega, ticks_add]
      exact gone.ticks _
    exact c.colored s hs ((loops (q + q)).symm.blank b)

theorem exists_prime : ∀ k, 2 ≤ k → ∃ p, IsPrime p ∧ p ∣ k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    by_cases h : IsPrime k
    · exact ⟨k, h, Nat.dvd_refl k⟩
    · have : ∃ d, d ∣ k ∧ d ≠ 1 ∧ d ≠ k := by
        refine Classical.byContradiction fun e => h ⟨hk, fun d hd => ?_⟩
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = k
          · exact Or.inr h2
          · exact absurd ⟨d, hd, h1, h2⟩ e
      obtain ⟨d, hd, h1, h2⟩ := this
      have h3 := Nat.le_of_dvd (by omega) hd
      have h4 : d ≠ 0 := by rintro rfl; have := Nat.eq_zero_of_zero_dvd hd; omega
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

theorem IsPrime.dvd_pow {p x : Nat} (hp : IsPrime p) : ∀ b, p ∣ x ^ b → p ∣ x
  | 0, h => by have := Nat.dvd_one.1 (by simpa using h); have := hp.1; omega
  | b + 1, h => by
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul_nat h with h | h
    · exact IsPrime.dvd_pow hp b h
    · exact h

/-- **Any number of colors.** With `k` colors, putting `q - 1` white beads after every bead
multiplies the count by `q` for every starting necklace only when `q = 1`, or when `k` is prime
and `q` is a power of `k`. -/
theorem necklace_any {k q : Nat} (hk : 2 ≤ k) (hq : 0 < q) :
    (∀ (n : Nat) (w : Word) (T : Nat), 0 < n → Beads k n w → Count k w T →
      Count k (stretch q w) (q * T)) ↔ q = 1 ∨ (IsPrime k ∧ ∃ a, q = k ^ a) := by
  constructor
  · intro works
    obtain ⟨p, hp, c, rfl⟩ := exists_prime k hk
    by_cases c1 : c = 1
    · subst c1
      rw [Nat.mul_one] at works ⊢
      exact Or.inr ⟨hp, (necklace hp hq).1 works⟩
    · left
      have c0 : c ≠ 0 := by rintro rfl; omega
      have w1 : Works (c * p) q := by rw [Nat.mul_comm c p]; exact works
      obtain ⟨a, ha⟩ := (necklace hp hq).1 (scale_works (by omega) w1)
      obtain ⟨p', hp', c', rfl⟩ := exists_prime c (by omega)
      have c0' : 0 < c' := Nat.pos_of_ne_zero (by rintro rfl; simp at c0)
      by_cases e : p' = p
      · subst e
        have w2 : Works (c' * (p' * p')) q := by
          rw [show c' * (p' * p') = p' * c' * p' by rw [Nat.mul_comm p' c', Nat.mul_assoc]]; exact w1
        have := no_square hp (a := a) (ha ▸ scale_works c0' w2)
        subst this; simpa using ha
      · have w2 : Works (c' * p * p') q := by
          rw [show c' * p * p' = p' * c' * p by
            rw [Nat.mul_assoc, Nat.mul_comm p p', ← Nat.mul_assoc, Nat.mul_comm c' p']]; exact w1
        obtain ⟨b, hb⟩ := (necklace hp' hq).1 (scale_works (Nat.mul_pos c0' hp.pos) w2)
        match a with
        | 0 => simpa using ha
        | a + 1 =>
          exfalso
          have : p ∣ p' ^ b := by rw [← hb, ha, Nat.pow_succ]; exact Nat.dvd_mul_left _ _
          rcases hp'.2 p (hp.dvd_pow b this) with h | h
          · have := hp.1; omega
          · exact e h.symm
  · rintro (rfl | ⟨hp, h⟩)
    · intro n w T _ _ c; rwa [stretch_one, Nat.one_mul]
    · exact (necklace hp hq).2 h

/-- Kagey's first conjecture in OEIS A355255: one black bead among `2 ^ a` visits exactly `2 ^ a`
necklaces with some black, and then turns white, `2 ^ a + 1` in all. -/
theorem kagey_first (a : Nat) : Count 2 (bead (2 ^ a)) (2 ^ a) ∧ Blank 2 (ticks (2 ^ a) (bead (2 ^ a))) := by
  have two : IsPrime 2 := ⟨by omega, fun d h => by have := Nat.le_of_dvd (by omega) h; have : d ≠ 0 := by
    { rintro rfl; have := Nat.eq_zero_of_zero_dvd h; omega }; omega⟩
  have one : Count 2 (fun _ => 1) 1 := by
    refine ⟨fun t ht b => ?_, fun s t _ _ => by omega, Or.inl fun i => ?_⟩
    · have : t = 0 := by omega
      subst this; exact absurd (b 0) (by simp only [ticks]; decide)
    · simp [ticks, tick]
  have c := count_stretch_pow two one a
  rw [Nat.mul_one] at c
  refine ⟨c, ?_⟩
  have h : ∀ k (w : Word), Cong 2 (ticks (2 ^ k) (stretch (2 ^ k) w)) (stretch (2 ^ k) (tick w)) := by
    intro k
    induction k with
    | zero => intro w; simp only [Nat.pow_zero, stretch_one]; exact Cong.rfl'
    | succ k ih =>
      intro w
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ, Nat.mul_comm], ← stretch_stretch 2 _ (by omega),
        ← stretch_stretch 2 _ (by omega)]
      exact (ticks_stretch_mul two _ _).trans (stretch_cong (ih w))
  refine (h a fun _ => 1).symm.blank (stretch_blank fun i => ?_)
  simp [tick]

end Necklace

#print axioms Necklace.necklace
#print axioms Necklace.necklace_any
#print axioms Necklace.kagey_first
