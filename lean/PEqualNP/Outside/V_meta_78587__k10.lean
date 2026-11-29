import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_78587__k10_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]
theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp
theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]
theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]
def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp
theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp
abbrev Stat := Sum Bool ℕ
def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false
def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m
def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)
def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)
def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)
def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)
def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])
theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega
def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g
theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg
theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]
def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc
theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp
theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega
theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h
theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false
theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2
theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false
theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp
theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])
theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]
def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)
theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩
theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)
def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs
def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws
theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d
theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)
theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)
theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)
theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp
theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]
theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]
theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h
theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih
def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a
theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho
theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu
theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'
def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)
open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))
theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]
theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range
abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x
theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩
theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun
theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega
abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)
theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)
theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p
def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat
def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat
def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))
theorem next_one {m y a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun m y s ((if neg then a ^^^ m else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]
theorem next_two_sorted {m y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])
theorem next_two {m y a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _
theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp
theorem next_complete {m y t ws} (h : NatRun m y t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) →
      next (m) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf
def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i
def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)
theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]
theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]
theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl
theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl
theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])
theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

theorem run_nil {α inv meet join y t} (h : @Run α inv meet join y t []) : False := by
  have key : ∀ t ws, @Run α inv meet join y t ws → ws ≠ [] := by
    intro t ws h
    induction h using Run.fold with
    | done => simp
    | perm hp _ ih => exact fun he => ih (List.Perm.eq_nil (he ▸ hp))
    | one => simp
    | two => simp
  exact key t [] h rfl
def isort (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)
inductive BT where
  | lf : BT
  | nd : BT → List ℕ → BT → BT
def leqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && leqL s t
  | _, _ => false
theorem leqL_eq : ∀ a b : List ℕ, leqL a b = true → a = b
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
      simp only [leqL, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, leqL_eq s t h.2]
  | [], _ :: _, h => by simp [leqL] at h
  | _ :: _, [], h => by simp [leqL] at h
theorem leqL_self : ∀ a : List ℕ, leqL a a = true
  | [] => rfl
  | a :: s => by simp [leqL, leqL_self s]
def ltL : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => Nat.blt a b || (Nat.beq a b && ltL s t)
def BT.mem : BT → List ℕ → Bool
  | .lf, _ => false
  | .nd l k r, x => leqL x k || (if ltL x k then l.mem x else r.mem x)
def BT.toList : BT → List (List ℕ)
  | .lf => []
  | .nd l k r => l.toList ++ k :: r.toList
theorem BT.mem_toList : ∀ (T : BT) (x : List ℕ), T.mem x = true → x ∈ T.toList
  | .lf, x, h => by simp [BT.mem] at h
  | .nd l k r, x, hm => by
      simp only [BT.mem, Bool.or_eq_true] at hm
      simp only [BT.toList, List.mem_append, List.mem_cons]
      rcases hm with he | hm
      · exact Or.inr (Or.inl (leqL_eq x k he))
      · split at hm
        · exact Or.inl (BT.mem_toList l x hm)
        · exact Or.inr (Or.inr (BT.mem_toList r x hm))
theorem all_app {α : Type} {p : α → Bool} {A B : List α} (ha : A.all p = true) (hb : B.all p = true) :
    (A ++ B).all p = true := by
  rw [List.all_append, ha, hb]; rfl
theorem cover {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BT) (L : List (List ℕ × List (ℕ × ℕ)))
    (hK : T.toList = L.map Prod.fst) (hL : L.all (fun kh => p kh.1 kh.2) = true) :
    ∀ x, T.mem x = true → ∃ h, p x h = true := by
  intro x hx
  have h1 := BT.mem_toList T x hx
  rw [hK, List.mem_map] at h1
  obtain ⟨kh, hkh, rfl⟩ := h1
  exact ⟨kh.2, List.all_eq_true.1 hL kh hkh⟩
def accD (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (Nat.xor w (Nat.shiftRight w d)) (accD d t)
def accM (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => bif Nat.testBit w q then accM q t else Nat.lor w (accM q t)
theorem accD_of (d i : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit i ≠ w.testBit (d + i) →
    (accD d ws).testBit i = true
  | [], w, hw, _ => by simp at hw
  | u :: t, w, hw, hne => by
      have e : accD d (u :: t) = (u ^^^ (u >>> d)) ||| accD d t := rfl
      rw [e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Bool.or_eq_true]
      rcases List.mem_cons.1 hw with rfl | hw'
      · left; cases h1 : w.testBit i <;> cases h2 : w.testBit (d + i) <;> simp_all
      · right; exact accD_of d i t w hw' hne
theorem accM_of (q p : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit p = true →
    w.testBit q = false → (accM q ws).testBit p = true
  | [], w, hw, _, _ => by simp at hw
  | u :: t, w, hw, hp, hq => by
      rcases List.mem_cons.1 hw with rfl | hw'
      · have e : accM q (w :: t) = w ||| accM q t := by simp [accM, hq]
        rw [e, Nat.testBit_or, hp, Bool.true_or]
      · have ih := accM_of q p t w hw' hp hq
        cases hu : Nat.testBit u q
        · have e : accM q (u :: t) = u ||| accM q t := by simp [accM, hu]
          rw [e, Nat.testBit_or, ih, Bool.or_true]
        · have e : accM q (u :: t) = accM q t := by simp [accM, hu]
          rw [e, ih]
theorem land_sub {R X i : ℕ} (h : Nat.beq (Nat.land R X) R = true) (hi : R.testBit i = true) :
    X.testBit i = true := by
  have he : (R &&& X) = R := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and] at h2
  exact h2
theorem land_of {R X : ℕ} (h : ∀ i, R.testBit i = true → X.testBit i = true) :
    Nat.beq (Nat.land R X) R = true := by
  have he : (R &&& X) = R := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : R.testBit i
    · rfl
    · rw [h i hi]; rfl
  exact Nat.beq_eq_true_eq _ _ ▸ he
def distOK (pD : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pD.all fun dr => Nat.beq (Nat.land dr.2 (accD dr.1 ws)) dr.2
def monoOK (pM : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pM.all fun qp => Nat.beq (Nat.land qp.2 (accM qp.1 ws)) qp.2
def via (y : ℕ) (pD pM : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) && distOK pD ws &&
    (ws.length != t + 1 || monoOK pM ws)
def prsOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) : Bool :=
  pD.all (fun dr => Nat.beq (Nat.land dr.2 (Nat.xor y (Nat.shiftRight y dr.1))) dr.2 &&
    Nat.beq (Nat.land dr.2 (Nat.xor m (Nat.shiftRight m dr.1))) 0) &&
  pM.all (fun qp => Nat.beq (Nat.land qp.2 y) qp.2 && !Nat.testBit y qp.1)
theorem land_zero {R X i : ℕ} (h : Nat.beq (Nat.land R X) 0 = true) (hi : R.testBit i = true) :
    X.testBit i = false := by
  have he : (R &&& X) = 0 := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at h2
  exact h2
theorem via_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} (hp : prsOK m y pD pM = true) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : via y pD pM t ws = true := by
  simp only [prsOK, Bool.and_eq_true, List.all_eq_true] at hp
  have hl := run_len h
  simp only [via, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨by rw [Nat.ble_eq]; exact hl, ?_⟩, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · right; rw [zero_done h rfl]; exact leqL_self _
    · left; simp only [bne_iff_ne, ne_eq]; omega
  · simp only [distOK, List.all_eq_true]
    intro dr hdr
    apply land_of
    intro i hi
    have h12 := hp.1 dr hdr
    have hy : (y ^^^ (y >>> dr.1)).testBit i = true := land_sub h12.1 hi
    have hmx : (m ^^^ (m >>> dr.1)).testBit i = false := land_zero h12.2 hi
    simp only [Nat.testBit_xor, Nat.testBit_shiftRight] at hy hmx
    have hmm : m.testBit i = m.testBit (dr.1 + i) := by
      cases h1 : m.testBit i <;> cases h2 : m.testBit (dr.1 + i) <;> simp_all
    by_contra hc
    have hall : ∀ w ∈ ws, w.testBit i = w.testBit (dr.1 + i) := by
      intro w hw
      by_contra hne
      exact hc (accD_of dr.1 i ws w hw hne)
    have := run_bits h i (dr.1 + i) hmm hall
    rw [this] at hy; simp at hy
  · by_cases hlen : ws.length = t + 1
    · right
      simp only [monoOK, List.all_eq_true]
      intro qp hqp
      have h1 := hp.2 qp hqp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      apply land_of
      intro p hpP
      have hyp : y.testBit p = true := land_sub h1.1 hpP
      by_contra hc
      have hle : ∀ w ∈ ws, w.testBit p ≤ w.testBit qp.1 := by
        intro w hw
        cases h2 : w.testBit p
        · exact Bool.false_le _
        · cases h3 : w.testBit qp.1
          · exact absurd (accM_of qp.1 p ws w hw h2 h3) hc
          · exact le_refl _
      have := bits_le h hlen p qp.1 hle
      rw [hyp, h1.2] at this
      exact absurd this (by decide)
    · left; simpa using hlen
def actL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, w => Nat.bit (w.testBit p) (actL ps w)
theorem actL_testBit : ∀ (pi : List ℕ) (w k : ℕ),
    (actL pi w).testBit k = (pi[k]?.map w.testBit).getD false
  | [], w, k => by simp [actL]
  | p :: ps, w, 0 => by simp [actL, Nat.testBit_bit_zero]
  | p :: ps, w, k + 1 => by simp [actL, Nat.testBit_bit_succ, actL_testBit ps w k]
theorem actL_and (pi : List ℕ) (a b : ℕ) : actL pi (a &&& b) = actL pi a &&& actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_and]
theorem actL_or (pi : List ℕ) (a b : ℕ) : actL pi (a ||| b) = actL pi a ||| actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_or]
theorem actL_xor (pi : List ℕ) (a b : ℕ) : actL pi (a ^^^ b) = actL pi a ^^^ actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_xor]
theorem run_act {m y : ℕ} (pi : List ℕ) (hm : actL pi m = m) (hy : actL pi y = y) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : NatRun m y t (ws.map (actL pi)) := by
  have h2 := Run.map (actL pi) (inv' := (· ^^^ m)) (meet' := (· &&& ·)) (join' := (· ||| ·))
    (fun a => by simp only [actL_xor, hm]) (fun a b => actL_and pi a b) (fun a b => actL_or pi a b) h
  rwa [hy] at h2
def symOK (m y : ℕ) (G : List (List ℕ)) : Bool :=
  G.all fun pi => Nat.beq (actL pi m) m && Nat.beq (actL pi y) y
theorem symOK_mem {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) {pi : List ℕ}
    (hpi : pi ∈ G) : actL pi m = m ∧ actL pi y = y := by
  have := List.all_eq_true.1 hG pi hpi
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩
def pre (y : ℕ) (pD : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) && distOK (pD.take 6) ws
theorem pre_of_via {y : ℕ} {pD pM : List (ℕ × ℕ)} {t : ℕ} {ws : List ℕ}
    (h : via y pD pM t ws = true) : pre y pD t ws = true := by
  unfold via at h
  unfold pre
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := h
  refine ⟨⟨h1, h2⟩, ?_⟩
  unfold distOK at h3 ⊢
  rw [List.all_eq_true] at h3 ⊢
  intro x hx
  exact h3 x (List.mem_of_mem_take hx)
def hfind (G : List (List ℕ)) (T : BT) (t : ℕ) (h : List (ℕ × ℕ)) (tag : ℕ) (ys : List ℕ) : Bool :=
  match h.lookup tag with
  | some j =>
    match G[j]? with
    | some pi => T.mem (t :: isort (ys.map (actL pi)))
    | none => false
  | none => false
theorem hfind_false {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) (T : BT) (t : ℕ)
    (ih : ∀ ws, NatRun m y t ws → T.mem (t :: isort ws) = false)
    (h : List (ℕ × ℕ)) (tag : ℕ) {ys : List ℕ} (hys : NatRun m y t ys) : hfind G T t h tag ys = false := by
  unfold hfind
  split
  · split
    · rename_i pi hpi
      have hmem : pi ∈ G := List.mem_of_getElem? hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hmem
      exact ih _ (run_act pi hm hy hys)
    · rfl
  · rfl
def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(next m (t + 2 - es.length) es
      (fun tag ys => pre y pD t ys && !T.mem (t :: isort ys) && via y pD pM t ys && !hfind G T t h tag ys))
theorem closure_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} (T : BT)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true) :
    ∀ t ws, NatRun m y t ws → T.mem (t :: isort ws) = false := by
  intro t
  induction t with
  | zero =>
    intro ws _
    cases hm : T.mem (0 :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp [stepOK] at hs
  | succ t ih =>
    intro ws hw
    cases hm : T.mem ((t + 1) :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp only [stepOK, Bool.not_eq_true'] at hs
      have hperm : (isort ws).Perm ws := List.perm_insertionSort _ _
      have hr : NatRun m y (t + 1) (isort ws) := Run.perm hperm.symm hw
      have hn := next_complete hr t rfl (isort ws) (List.Perm.refl _)
        (fun tag ys => pre y pD t ys && !T.mem (t :: isort ys) && via y pD pM t ys && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [pre_of_via (via_sound hp hys), via_sound hp hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [hn] at hs; cases hs
def rootOK (y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap : ℕ) (zs : List ℕ) : Bool :=
  !via y pD pM cap zs || T.mem (cap :: isort zs) || G.any (fun pi => T.mem (cap :: isort (zs.map (actL pi))))
theorem cert_core {m y : ℕ} {xs : List ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} {T : BT} {cap : ℕ}
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true)
    {s' : ℕ} (hs' : s' ≤ cap) {ws : List ℕ} (hsub : ws.Sublist xs) (hr : NatRun m y s' ws) : False := by
  have hmem := List.all_eq_true.1 hi _ (List.mem_sublists.2 hsub)
  revert hr hmem
  cases ws with
  | nil => intro hr _; exact run_nil hr
  | cons a r =>
    intro hr hmem
    have hcap : NatRun m y cap (a :: r) := extend_run hr hs'
    have hd := via_sound hp hcap
    have hc := closure_sound T hp hG hT cap (a :: r) hcap
    have hg : (G.any fun pi => T.mem (cap :: isort ((a :: r).map (actL pi)))) = false := by
      rw [List.any_eq_false]
      intro pi hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hpi
      rw [closure_sound T hp hG hT cap _ (run_act pi hm hy hcap)]
      simp
    unfold rootOK at hmem
    rw [hd, hc, hg] at hmem
    simp at hmem
theorem lb_cert {n : ℕ} (f : BFn n) (l : List ℕ) (m y : ℕ) (xs : List ℕ)
    (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap lb : ℕ)
    (hlb : cap + 1 = lb)
    (hm : m = 2 ^ l.length - 1)
    (hy : encL f l = y)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map
      (fun a => encL a l) = xs)
    (hnc : ∃ a b : Fin n → Bool, f a ≠ f b)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true) :
    ∀ s, HasCircuitSize n f s → lb ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hr : NatRun m (encL f l) s' (ws.map fun a => encL a l) :=
    Run.map (fun a : BFn n => encL a l) (fun a => by rw [hm]; exact encL_inv a l)
      (fun a b => encL_and a b l) (fun a b => encL_or a b l) hrun
  rw [hy] at hr
  have hsub' : (ws.map fun a => encL a l).Sublist xs := by rw [← hxs]; exact hsub.map _
  exact cert_core hp hG hT hi (by omega) hsub' hr
def ofL : List (List ℕ) → BT
  | [] => BT.lf
  | k :: r => BT.nd BT.lf k (ofL r)
theorem mem_ofL : ∀ (S : List (List ℕ)) (x : List ℕ), (ofL S).mem x = true → x ∈ S
  | [], x, h => by simp [ofL, BT.mem] at h
  | k :: r, x, h => by
      simp only [ofL, BT.mem, Bool.or_eq_true] at h
      rcases h with he | hm
      · exact List.mem_cons.2 (Or.inl (leqL_eq x k he))
      · split at hm
        · simp [BT.mem] at hm
        · exact List.mem_cons.2 (Or.inr (mem_ofL r x hm))
def ofB : ℕ → List (List ℕ) → BT
  | 0, _ => BT.lf
  | f + 1, l =>
    match l.drop (l.length / 2) with
    | [] => BT.lf
    | k :: r => BT.nd (ofB f (l.take (l.length / 2))) k (ofB f r)
theorem mem_ofB : ∀ (f : ℕ) (l : List (List ℕ)) (x : List ℕ), (ofB f l).mem x = true → x ∈ l
  | 0, l, x, h => by simp [ofB, BT.mem] at h
  | f + 1, l, x, h => by
      unfold ofB at h
      split at h
      · simp [BT.mem] at h
      · rename_i k r hd
        simp only [BT.mem, Bool.or_eq_true] at h
        rcases h with he | hm
        · have hk : k ∈ l.drop (l.length / 2) := by
            rw [hd]
            exact List.mem_cons.2 (Or.inl rfl)
          rw [leqL_eq x k he]
          exact List.mem_of_mem_drop hk
        · split at hm
          · exact List.mem_of_mem_take (mem_ofB f _ x hm)
          · have hk : x ∈ l.drop (l.length / 2) := by
              rw [hd]
              exact List.mem_cons.2 (Or.inr (mem_ofB f r x hm))
            exact List.mem_of_mem_drop hk
theorem ok_ofL {p : List ℕ → List (ℕ × ℕ) → Bool} (S : List (List ℕ))
    (hS : S.all (fun x => p x []) = true) : ∀ x, (ofB 12 S).mem x = true → ∃ h, p x h = true := by
  intro x hx
  exact ⟨[], List.all_eq_true.1 hS x (mem_ofB 12 S x hx)⟩
theorem ok_nd {p : List ℕ → List (ℕ × ℕ) → Bool} {l r : BT} {k : List ℕ}
    (hl : ∀ x, l.mem x = true → ∃ h, p x h = true) (hk : p k [] = true)
    (hr : ∀ x, r.mem x = true → ∃ h, p x h = true) :
    ∀ x, (BT.nd l k r).mem x = true → ∃ h, p x h = true := by
  intro x hx
  simp only [BT.mem, Bool.or_eq_true] at hx
  rcases hx with he | hm
  · rw [leqL_eq x k he]
    exact ⟨[], hk⟩
  · split at hm
    · exact hl x hm
    · exact hr x hm
theorem acs {q : List ℕ → Bool} {k : List ℕ} {S : List (List ℕ)} (h : (k :: S).all q = true) :
    q k = true ∧ S.all q = true := by
  simpa [List.all_cons, Bool.and_eq_true] using h
def tableFn (a : Nat) (x : Fin 6 → Bool) : Bool := a.testBit (tableIndex x)
lemma vectorSix (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
  funext i
  fin_cases i <;> rfl
lemma equalSix {f g : BFn 6}
    (h : ∀ a b c d e v : Bool, f ![a, b, c, d, e, v] = g ![a, b, c, d, e, v]) : f = g := by
  funext x
  rw [vectorSix x]
  exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
def witnessCirc : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.and, [6, 14]⟩], 15⟩
lemma upper : HasCircuitSize 6 (tableFn 17213016027577747584) 10 := by
  refine ⟨witnessCirc, by simp [FanInTwo, witnessCirc], by decide, ?_⟩
  have eq : (fun x : Fin 6 → Bool => witnessCirc.eval (List.ofFn x)) = (tableFn 17213016027577747584) :=
    equalSix (by decide)
  exact congrFun eq
def L_ : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
def M_ : ℕ := 18446744073709551615
def Y_ : ℕ := 17213016027577747584
def XS_ : List ℕ := [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320]
def PD_ : List (ℕ × ℕ) := [(2,1538208352744024736),(1,1842147691011820736),(4,4191677127229448),(8,3951687942039560),(32,33579616),(16,4398147200096),(12,3946071045588616),(28,60178704014),(6,97787589629774498),(31,5119237441),(7,89275075009268113),(14,933911771429634),(3,1386255176200657296),(24,60331550828),(30,14351016707),(15,342090808643905),(33,462487024),(5,114821689707564228),(9,6643891832289476),(10,7690922051219618),(17,32506888912624),(18,19073250931640),(20,4461972850254),(34,391688760),(36,34506286),(40,944234),(45,524167),(48,26208),(44,943758)]
def PM_ : List (ℕ × ℕ) := [(0,17213016027577747584),(1,17213016027577747584),(2,17213016027577747584),(3,17213016027577747584),(4,17213016027577747584),(5,17213016027577747584),(6,17213016027577747584),(8,17213016027577747584),(9,17213016027577747584),(10,17213016027577747584),(12,17213016027577747584),(13,17213016027577747584),(14,17213016027577747584),(16,17213016027577747584),(17,17213016027577747584),(18,17213016027577747584),(19,17213016027577747584),(20,17213016027577747584),(24,17213016027577747584),(25,17213016027577747584),(28,17213016027577747584),(32,17213016027577747584),(33,17213016027577747584),(34,17213016027577747584),(35,17213016027577747584),(36,17213016027577747584),(40,17213016027577747584),(42,17213016027577747584),(44,17213016027577747584),(48,17213016027577747584),(49,17213016027577747584),(50,17213016027577747584),(51,17213016027577747584),(52,17213016027577747584),(56,17213016027577747584),(60,17213016027577747584)]
def G_ : List (List ℕ) := []
noncomputable section
def a : ℕ := 17361641481138401520
def b : ℕ := 12297829382473034410
def c : ℕ := 14757395258967641292
def d : ℕ := 18446462603027742720
def e : ℕ := 18446744069414584320
def f : ℕ := 18374966859414961920
def g : ℕ := 18442521884633399280
def h : ℕ := 14754017507706719424
def i : ℕ := 12295014589755599520
def j : ℕ := 18442240478376099840
def k : ℕ := 18442521880339415040
def l : ℕ := 18446744073709486080
def m : ℕ := 1085102592571150095
def n : ℕ := 17216961134889585868
def o : ℕ := 17216886076613765802
def p : ℕ := 18446650250148948650
def q : ℕ := 18446744072850558156
def r : ℕ := 3689348814741910323
def s : ℕ := 6148914691236517205
def t : ℕ := 4294967295
def u : ℕ := 281470681808895
def v : ℕ := 71777214294589695
def w : ℕ := 17216961135462248174
def x : ℕ := 18446727516610560000
def y : ℕ := 18446744073456844800
def z : ℕ := 12297829379609722880
def A : ℕ := 14757170082422194176
def B : ℕ := 17361641477096079360
def C : ℕ := 17361376567555522560
def D : ℕ := 16204198715729174752
def E : ℕ := 17216698429492559872
def F : ℕ := 17216961131453612032
def G : ℕ := 18374686483949813760
def H : ℕ := 18374966855136706560
def I : ℕ := 12249977906276641280
def J : ℕ := 14699973487531969536
def K : ℕ := 11574427654092267680
def L : ℕ := 13889313184910721216
def M : ℕ := 18374873400926579200
def N : ℕ := 18374966858559310848
def O : ℕ := 12297641735351828480
def P : ℕ := 14757395255531667456
def Q : ℕ := 18446744073456906480
def R : ℕ := 18446727516610621680
def S : ℕ := 18446744072277895850
def T : ℕ := 18446687779573189836
def U : ℕ := 18446744072850505728
def V : ℕ := 18446650250148904960
def W : ℕ := 18085043205308416000
def X : ℕ := 18229445395933298688
def Y : ℕ := 18446744071705233544
def Z : ℕ := 18446612720724707464
def a0 : ℕ := 18085043209519168250
def a1 : ℕ := 18229723555195321596
def a2 : ℕ := 17149969068787297792
def a3 : ℕ := 9838263505978427528
def a4 : ℕ := 18442521884617670400
def a5 : ℕ := 18442520853841248000
def a6 : ℕ := 18420003542893920160
def a7 : ℕ := 18429010879589711808
def a8 : ℕ := 18422818335611355050
def a9 : ℕ := 18432388630850633676
def b0 : ℕ := 1080880403494997760
def b1 : ℕ := 18446462598732840960
def b2 : ℕ := 18446742978492890880
def b3 : ℕ := 18446744073692839680
def b4 : ℕ := 17294086455919964160
def b5 : ℕ := 17361641481138339840
def b6 : ℕ := 4222189076152335
def b7 : ℕ := 17361641479790960800
def b8 : ℕ := 17361588498421825728
def b9 : ℕ := 17365863670214553855
def c0 : ℕ := 18446744073658957824
def c1 : ℕ := 18446738554676510720
def c2 : ℕ := 18082228416633958640
def c3 : ℕ := 18226332609794863344
def c4 : ℕ := 18445055228143861760
def c5 : ℕ := 18445899631599550464
def c6 : ℕ := 18446462603026759680
def c7 : ℕ := 18446744004990074880
def c8 : ℕ := 18446744069415567375
def c9 : ℕ := 18446462667452252175
def d0 : ℕ := 18445336677350834170
def d1 : ℕ := 18445899635894321148
def d2 : ℕ := 18445336673056194560
def d3 : ℕ := 18445618178097414144
def d4 : ℕ := 14756269341880667336
def d5 : ℕ := 14758239696782871759
def d6 : ℕ := 12297266423929547432
def d7 : ℕ := 17149894301996591616
def d8 : ℕ := 17149969068216863744
def d9 : ℕ := 18226345803934399728
def e0 : ℕ := 18082228416801733360
def e1 : ℕ := 12299236778831751855
def e2 : ℕ := 18446744009285042160
def e3 : ℕ := 18446744073708568560
def e4 : ℕ := 18442516387075259120
def e5 : ℕ := 18442521884583066864
def e6 : ℕ := 18085043209350738160
def e7 : ℕ := 18229710309516177648
def e8 : ℕ := 14757395207428033728
def e9 : ℕ := 14757395258966854848
def f0 : ℕ := 12297829339523361440
def f1 : ℕ := 12297829382472379040
def f2 : ℕ := 12297829381900372104
def f3 : ℕ := 14757320200119158920
def f4 : ℕ := 18438018216285503456
def f5 : ℕ := 18442505391958978800
def f6 : ℕ := 18442521884381737200
def f7 : ℕ := 16927600443031988906
def f8 : ℕ := 17072245467975044300
def f9 : ℕ := 17213020425085308096
def g0 : ℕ := 17212945383989226144
def g1 : ℕ := 17938111029669066992
def g2 : ℕ := 18442428082547632800
def g3 : ℕ := 18442521883774602432
def g4 : ℕ := 14757395258967623816
def g5 : ℕ := 12297829382473025672
def g6 : ℕ := 12297829382472990720
def g7 : ℕ := 14757395258967588864
def g8 : ℕ := 17207390839652535500
def g9 : ℕ := 17361641481138380960
def h0 : ℕ := 17197745778192984746
def h1 : ℕ := 17361641481138389184
def h2 : ℕ := 17940362863843014904
def h3 : ℕ := 17213020425657839328
def h4 : ℕ := 18082228412591636480
def h5 : ℕ := 18226067696211984384
def h6 : ℕ := 18446674533893996544
def h7 : ℕ := 18446744072109424640
def h8 : ℕ := 11574251045037015040
def h9 : ℕ := 12249977903424471040
def i0 : ℕ := 14699749187159851008
def i1 : ℕ := 18446462602168762368
def i2 : ℕ := 13889313181676863488
def i3 : ℕ := 18446650245854003200
def i4 : ℕ := 18446462602741415936
def i5 : ℕ := 18446725304702468096
def i6 : ℕ := 17357137812790505696
def i7 : ℕ := 17072280789247118540
def i8 : ℕ := 16927529800487840426
def S_0 : List (List ℕ) := [[3,b,c,18370458793020553968,c0],[3,b,c,18370463191033511152,c1],[3,b,c,18374399485611343872,g],[3,b,c,18442516387024926960,l],[3,b,c,e4,c0],[3,b,c,e5,c1],[3,b,f9,b7,d],[3,b,f9,b5,d],[3,b,f9,a,x],[3,b,n,18370463191033511152,x],[3,c,g0,b8,e],[3,c,g0,b5,e],[3,c,g0,a,y],[3,c,o,18370458793020553968,y],[4,12295014589722044576,h,a,d,e],[4,12295014589722044576,c,a,18442240478325768192,e],[4,i,14754013109660207296,a,d,e],[4,i,h,D,d,e],[4,i,h,17212757779817693184,a,e],[4,i,h,17213020421650120704,a,d],[4,i,h,17215572529585455104,a,e],[4,i,h,17215835214366900224,a,d],[4,i,h,17216135479539007488,a,e],[4,i,h,17216398172910256128,a,d],[4,i,h,E,a,e],[4,i,h,F,a,d],[4,i,h,b8,d,e],[4,i,h,b7,d,e],[4,i,h,b5,d,e],[4,i,h,a,h4,d],[4,i,h,a,W,d],[4,i,h,a,h5,e],[4,i,h,a,X,e],[4,i,h,a,j,k],[4,i,h,a,j,e],[4,i,h,a,k,d],[4,i,h,a,c4,e],[4,i,h,a,d2,d],[4,i,h,a,d3,e],[4,i,h,a,c5,d],[4,i,h,a,c6,e],[4,i,h,a,d,c7],[4,i,h,a,d,e],[4,i,h,a,d,c8],[4,i,h,a,d,18446744071704709248],[4,i,h,a,d,Y],[4,i,h,a,d,18446744072849719296],[4,i,h,a,d,U],[4,i,h,a,d,y],[4,i,h,a,c9,e],[4,i,h,a,18446612686364969088,e],[4,i,h,a,Z,e],[4,i,h,a,18446650207199232000,e],[4,i,h,a,V,e],[4,i,h,a,x,e],[4,i,h,b9,d,e],[4,i,h,g1,d,e],[4,i,h,h2,d,e],[4,i,h,c2,d,e],[4,i,h,e6,d,e],[4,i,h,c3,d,e],[4,i,h,e7,d,e],[4,i,h,d,18446727516357980400,e],[4,i,14754017559246326988,a,d,e],[4,i,d4,a,j,e],[4,i,e8,a,j,e],[4,i,e9,a,j,e],[4,i,c,D,18437736878747680768,e],[4,i,c,D,j,e],[4,i,c,17212757779817693184,a,e],[4,i,c,17216398172910256128,a,j],[4,i,c,F,a,j],[4,i,c,b8,j,e],[4,i,c,b7,j,e],[4,i,c,b5,G,e],[4,i,c,b5,j,e],[4,i,c,a,h4,j],[4,i,c,a,W,j],[4,i,c,a,h5,e],[4,i,c,a,18370182884321394688,e],[4,i,c,a,G,y],[4,i,c,a,18437736878747680768,e],[4,i,c,a,j,k],[4,i,c,a,j,d2],[4,i,c,a,j,c5],[4,i,c,a,j,c7],[4,i,c,a,j,e],[4,i,c,a,j,c8],[4,i,c,a,j,18446744071704709248],[4,i,c,a,j,Y],[4,i,c,a,j,18446744072849719296],[4,i,c,a,j,U],[4,i,c,a,j,y],[4,i,c,a,18442390561713326208,e],[4,i,c,a,18442428082547589120,e],[4,i,c,a,18442505391958917120,e],[4,i,c,a,18442521883774550016,d],[4,i,c,a,18443084903306428416,e],[4,i,c,g1,j,e],[4,i,c,c2,j,e],[4,i,c,c3,j,e],[4,i,c,c3,d,e]]
def K_1 : List ℕ := [4,i,c,j,18442505391707320560,e]
def S_1 : List (List ℕ) := [[4,i,d5,a,j,e],[4,i,f9,a,d,e],[4,i,17216398176346229964,a,j,e],[4,i,n,a,j,e],[4,12295014589756254890,h,a,d,e],[4,d6,h,a,k,d],[4,O,c,g0,a,e],[4,f0,h,a,k,d],[4,12297829382304604320,c,a,M,l],[4,f1,h,a,k,d],[4,g6,c,a,g2,e],[4,b,14754013109660207296,a,18442516382781276160,d],[4,b,h,D,18438018211992567808,d],[4,b,h,D,k,d],[4,b,h,17213020421650120704,a,d],[4,b,h,17215572529585455104,a,k],[4,b,h,E,a,k],[4,b,h,b8,k,d],[4,b,h,b7,k,d],[4,b,h,b5,H,d],[4,b,h,b5,k,d],[4,b,h,a,h4,d],[4,b,h,a,h5,k],[4,b,h,a,X,k],[4,b,h,a,18370463186789859328,d],[4,b,h,a,H,x],[4,b,h,a,18438018211992567808,d],[4,b,h,a,j,k],[4,b,h,a,18442428082547589120,e],[4,b,h,a,k,c4],[4,b,h,a,k,d3],[4,b,h,a,k,c6],[4,b,h,a,k,d],[4,b,h,a,k,c9],[4,b,h,a,k,18446612686364969088],[4,b,h,a,k,Z],[4,b,h,a,k,18446650207199232000],[4,b,h,a,k,V],[4,b,h,a,k,x],[4,b,h,a,18442521882629539968,d],[4,b,h,a,18442521883774550016,d],[4,b,h,a,18442521884381675520,d],[4,b,h,a,18443929276697804800,d],[4,b,h,g1,k,d],[4,b,h,c2,k,d],[4,b,h,c2,d,e],[4,b,h,c3,k,d],[4,b,h,18442505391707320560,k,d],[4,b,14757382013288497344,a,N,l],[4,b,P,f9,a,d],[4,b,g7,a,g3,d],[4,b,c,d7,a,y],[4,b,c,d8,a,x],[4,b,c,b8,g2,e],[4,b,c,b7,g3,d],[4,b,c,b5,g2,e],[4,b,c,b5,g3,d],[4,b,c,a,18302815806871874048,c0],[4,b,c,a,18302908165009755136,c1],[4,b,c,a,18374399485611343872,f],[4,b,c,a,18374873400070932480,l],[4,b,c,a,M,y],[4,b,c,a,M,c0],[4,b,c,a,N,x],[4,b,c,a,N,c1],[4,b,c,a,j,18442521882629539968],[4,b,c,a,18442251473492380160,e],[4,b,c,a,18442390561713326208,k],[4,b,c,a,18442427395352865280,y],[4,b,c,a,18442428082547624064,e],[4,b,c,a,g2,y],[4,b,c,a,18442521880540744704,d],[4,b,c,a,18442521883762019328,x],[4,b,c,a,18442521883774584960,d],[4,b,c,a,g3,x],[4,b,c,h4,d9,d],[4,b,c,c2,f,18446738511726837760],[4,b,c,c2,f,c1],[4,b,c,e0,h5,e],[4,b,c,e0,G,y],[4,b,c,W,X,g],[4,b,c,W,18370463191033511152,d],[4,b,c,W,e5,d],[4,b,c,18085043209350676480,g,d],[4,b,c,e6,g,c1],[4,b,c,c3,f,18446744073658171392],[4,b,c,c3,f,c0],[4,b,c,d9,H,x],[4,b,c,X,18370458793020553968,e],[4,b,c,X,e4,e],[4,b,c,18229710309516115968,g,e],[4,b,c,e7,g,c0],[4,b,c,M,18442516386823598320,l],[4,b,c,M,e4,y],[4,b,c,N,18442505391908647152,l],[4,b,c,N,e5,x],[4,b,c,f,f5,c0]]
def K_2 : List ℕ := [4,b,c,f,f6,c1]
def S_2 : List (List ℕ) := [[4,b,c,18442516387024926960,d,e],[4,b,c,e4,d,y],[4,b,c,e4,p,y],[4,b,c,e4,Q,l],[4,b,c,e5,x,e],[4,b,c,e5,x,q],[4,b,c,e5,R,l],[4,b,c,g,x,y],[4,b,c,g,R,c0],[4,b,c,g,c1,Q],[4,b,d8,n,a,x],[4,b,17204013088391613632,a,d,e],[4,b,g8,a,f,x],[4,b,17213020421650120704,f9,a,d],[4,b,f9,F,a,d],[4,b,f9,B,a,d],[4,b,f9,a,j,e],[4,b,f9,a,k,d],[4,b,f9,a,d,e],[4,b,f9,a,d,S],[4,b,f9,a,d,l],[4,b,f9,a,V,e],[4,b,17216945682169856000,a,f,q],[4,b,17216961134889568392,a,f,d],[4,b,n,B,18370463191033511152,d],[4,b,n,b7,g,d],[4,b,n,b5,g,d],[4,b,n,g9,f,d],[4,b,n,a,M,l],[4,b,n,a,f,h6],[4,b,n,a,f,18446709855705038848],[4,b,n,a,f,18446720893770989568],[4,b,n,a,f,x],[4,b,n,a,f,c1],[4,b,n,a,a4,x],[4,b,n,a,g,x],[4,e1,h,a,k,d],[4,h,g0,a,d,e],[4,h,17215760176706661034,a,k,d],[4,h,o,a,k,d],[4,c,d7,o,a,y],[4,c,17194930985475549856,a,d,e],[4,c,h0,a,f,y],[4,c,17212757779817693184,g0,a,e],[4,c,g0,E,a,e],[4,c,g0,C,a,e],[4,c,g0,a,j,e],[4,c,g0,a,k,d],[4,c,g0,a,d,e],[4,c,g0,a,d,U],[4,c,g0,a,T,e],[4,c,g0,a,e,l],[4,c,17216886076613757064,a,f,e],[4,c,o,C,18370458793020553968,e],[4,c,o,b8,g,e],[4,c,o,b5,g,e],[4,c,o,h1,f,e],[4,c,o,a,N,l],[4,c,o,a,f,h7],[4,c,o,a,f,18446744073187360768],[4,c,o,a,f,18446744073389473792],[4,c,o,a,f,y],[4,c,o,a,f,c0],[4,c,o,a,a5,y],[4,c,o,a,g,y],[4,c,17216961135226388480,a,f,p],[4,f7,n,a,f,d],[4,f8,o,a,f,e],[4,o,n,a,f,l],[4,17216956720235850410,a,f,d,q],[4,17216956720235850410,a,f,x,q],[4,17216961135428553932,a,f,p,e],[4,17216961135428553932,a,f,p,y],[4,w,a,M,d,18446744072850540680],[4,w,a,N,18446650250148939912,e],[4,w,a,f,18446650249289959560,l],[5,3435973836,b,F,a,f,d],[5,4278255360,b,c,a,k,d],[5,4293984240,b,c,a,k,d],[5,4294901760,b,c,a,M,e],[5,4294901760,c,o,a,f,e],[5,t,i,h,a,d],[5,t,i,h,a,d,e],[5,t,i,c,a,j],[5,t,i,c,a,j,e],[5,t,b,h,a,k,d],[5,187647121205930,c,E,a,f,e],[5,264917625139440,b,c,g,d,e]]
def K_3 : List ℕ := [5,280375465148160,b,c,a,j,e]
def S_3 : List (List ℕ) := [[5,281406257299440,b,c,a,j,e],[5,281470681743360,b,c,a,N,d],[5,281470681743360,b,n,a,f,d],[5,u,i,h,a,d,e],[5,u,i,h,a,e],[5,u,i,c,a,j,e],[5,u,b,h,a,k],[5,u,b,h,a,k,d],[5,b6,i,h,a,d,e],[5,b6,i,c,a,j,e],[5,b6,b,h,a,k,d],[5,4222193370136575,b,h,a,k,d],[5,4222193370136575,b,h,a,d],[5,4503595333451775,i,c,a,j,e],[5,4503595333451775,i,c,a,e],[5,67818912035696880,b,c,f,d,e],[5,v,i,h,a,d,e],[5,v,i,c,a,j,e],[5,v,b,h,a,k,d],[5,217298677725659136,b,c,a,X,f],[5,217298677725659136,b,c,a,f,d],[5,361695349368094720,b,c,a,W,f],[5,361695349368094720,b,c,a,f,e],[5,1008821709928664576,b,c,a,d,e],[5,1080874905936857600,b,c,a,d,e],[5,1080880403444665344,b,c,a,d,e],[5,b0,i,c,a,d,e],[5,b0,b,h,a,d,e],[5,b0,b,c,D,d,e],[5,b0,b,c,E,a,e],[5,b0,b,c,F,a,d],[5,b0,b,c,a,W,d],[5,b0,b,c,a,X,e],[5,b0,b,c,a,j,e],[5,b0,b,c,a,k,d],[5,b0,b,c,a,d,e],[5,b0,b,c,a,d,18446744069615913984],[5,b0,b,c,a,d,18446744069616700428],[5,b0,b,c,a,d,Y],[5,b0,b,c,a,d,U],[5,b0,b,c,a,d,y],[5,b0,b,c,a,18446473598144023040,e],[5,b0,b,c,a,18446473641093696010,e],[5,b0,b,c,a,Z,e],[5,b0,b,c,a,V,e],[5,b0,b,c,a,x,e],[5,b0,b,n,a,d,e],[5,b0,c,o,a,d,e],[5,1080880403495059200,b,c,a,d,e],[5,1080880404300316416,b,c,a,d,e],[5,1080880404837195520,b,c,a,d,e],[5,1080880407521591040,1085086039514480640,b,c,a,e],[5,1080880407521591040,b,c,a,d,e],[5,1080880407521591040,b,c,a,x,e],[5,1080880407537319920,b,c,a,d,e],[5,1080933180053143296,b,c,a,d,e],[5,1080968364425240320,b,c,a,d,e],[5,1081144286285725440,1085367505901322240,b,c,a,d],[5,1081144286285725440,b,c,a,d,e],[5,1081144286285725440,b,c,a,d,y],[5,1081144290312257280,b,c,a,d,e]]
def K_4 : List ℕ := [5,1081145317077876720,b,c,a,d,e]
def S_4 : List (List ℕ) := [[5,1085086035472220160,b,c,a,f,y],[5,1085086039514480640,b,c,a,f,e],[5,1085086039514480640,b,c,a,a4,e],[5,1085086039514480640,b,c,a,g,e],[5,1085102592318504960,b,c,a,f,x],[5,m,i,h,a,d,e],[5,m,i,h,d,e],[5,m,i,c,a,j,e],[5,m,i,c,j,e],[5,m,b,h,a,k,d],[5,m,b,h,k,d],[5,1085367505901322240,b,c,a,f,d],[5,1085367505901322240,b,c,a,a5,d],[5,1085367505901322240,b,c,a,g,d],[5,1148435428713435120,b,c,a,d,e],[5,1152640033925038080,b,c,a,f,e],[5,1152921500311879680,b,c,a,f,d],[5,2233819500556328704,b,c,D,d,e],[5,2233819500556328704,b,c,a,d,e],[5,2459565876494606882,c,a,f,Z,e],[5,2459715994191571626,3689573990428311552,c,a,f,d],[5,2459715994191571626,c,a,f,d,e],[5,2459715994191571626,c,a,f,d,U],[5,2459715994191571626,c,a,g,d,e],[5,2459715996482185898,c,a,f,d,e],[5,2497996591033133738,c,a,f,d,e],[5,3038287261355125418,c,a,f,d,e],[5,3038428546443422378,c,a,f,d,e],[5,3472540227093983472,b,c,g,d,e],[5,3526583422635012336,b,c,f,d,e],[5,3674993371882992384,b,h,a,d,e],[5,3688504376926679856,b,h,a,d,e],[5,3689292520605548544,c,o,a,f,e],[5,3689348813882916864,b,c,a,f,x],[5,r,i,h,a,d,e],[5,r,i,c,a,j,e],[5,r,i,a,j,e],[5,r,b,h,a,k,d],[5,3689423872731381760,b,c,a,f,d],[5,3689573990428311552,b,c,a,f,d],[5,3689573990428311552,b,c,a,g,d],[5,3689573990428311552,c,o,a,f,d],[5,3692726566002832191,i,h,a,d,e],[5,3692726566002832191,i,a,d,e],[5,3692726566002832191,b,h,a,k,d],[5,3692726566002832191,b,a,k,d],[5,3746994885677285376,b,c,a,f,d],[5,4539697694678990592,b,c,a,d,e],[5,4539697697900265216,b,c,a,d,e],[5,4539908800911572736,b,c,a,d,e],[5,4553208699722678064,b,c,a,d,e],[5,4557361352217133056,b,c,a,f,e],[5,4557642818603974656,b,c,a,f,d],[5,4919131752989213764,b,a,f,d,Y],[5,4919131755279862988,6148820870539182080,b,a,f,e],[5,4919131755279862988,b,a,f,d,e],[5,4919131755279862988,b,a,f,V,e],[5,4919131755279862988,b,a,g,d,e]]
def K_5 : List ℕ := [5,4919281872976792780,b,a,f,d,e]
def S_5 : List (List ℕ) := [[5,4957412936228064460,b,a,f,d,e],[5,5497853137849732300,b,a,f,d,e],[5,5497994422938029260,b,a,f,d,e],[5,5787213829741015280,b,c,g,d,e],[5,5832250513209487600,b,c,f,d,e],[5,6124988953138320640,i,c,a,d,e],[5,6147507294877799760,i,c,a,d,e],[5,6148820867675914240,b,c,a,f,y],[5,6148820868248567808,b,c,a,f,e],[5,6148820870539182080,b,c,a,f,e],[5,6148820870539182080,b,c,a,g,e],[5,6148820870539182080,b,n,a,f,e],[5,6148914689804861440,b,n,a,f,d],[5,s,i,h,a,d,e],[5,s,i,c,a,j,e],[5,s,b,h,a,k,d],[5,s,h,a,k,d],[5,6151729483953952095,i,h,a,d,e],[5,6151729483953952095,i,c,a,j,e],[5,6151729483953952095,h,a,d,e],[5,6151729483953952095,c,a,j,e],[5,6196671616579993600,b,c,a,f,e],[5,6845575888801652480,b,c,a,d,e],[5,6845575891486048000,b,c,a,d,e],[5,6845751810662137600,b,c,a,d,e],[5,6868094230541131600,b,c,a,d,e],[5,6872211560685568000,b,c,a,f,e],[5,6872493027072409600,b,c,a,f,d],[5,8102099357864587376,b,c,g,d,e],[5,8138128704647753968,b,c,f,d,e],[5,8608349214746279936,8608480565726806016,b,c,a,f],[5,8608349214746279936,b,c,a,f,e],[5,8608349214746279936,b,c,a,f,Y],[5,8608349214746279936,b,c,a,g,e],[5,8608349217036894208,b,c,a,f,e],[5,8608480565726806016,b,c,a,f,d],[5,8608480565726806016,b,c,a,f,Z],[5,8608480565726806016,b,c,a,g,d],[5,8608630683423735808,b,c,a,f,d],[5,8646629811587842048,b,c,a,f,e],[5,8646761746675007488,b,c,a,f,d],[5,9151454082924314368,b,c,a,d,e],[5,9187061766998130688,b,c,a,f,e],[5,9187201948296675328,b,c,a,f,d],[5,9836011671804479616,i,h,a,d,e],[5,9836011671804479616,i,c,a,j,e],[5,9836011671804479616,b,h,a,k,d],[5,a3,i,h,a,d,e],[5,a3,i,c,a,j,e],[5,a3,b,h,a,k,d],[5,10304393179985645312,b,c,a,d,e],[5,h8,c,o,a,f,e],[5,K,I,L,J,d,e],[5,K,I,h,a,d,e],[5,K,I,c,a,j,e],[5,K,I,c,f5,d,e],[5,K,i,h,a,d,e],[5,K,i,c,a,j,e],[5,K,b,h,a,k,d],[5,K,b,c,W,g,d],[5,K,b,c,e4,d,e],[5,K,b,c,g,x,e]]
def K_6 : List ℕ := [5,K,c,d7,a,d,e]
def S_6 : List (List ℕ) := [[5,11574515958619894000,b,c,g,d,e],[5,11597033956761989360,b,c,f,d,e],[5,11719116830221183658,c,a,f,d,e],[5,h9,b,h,a,d,e],[5,h9,b,c,a,f,x],[5,I,i,h,a,d,e],[5,I,i,c,a,j,e],[5,I,b,h,a,j,e],[5,I,b,h,a,k,d],[5,I,b,h,a,d,e],[5,I,b,c,a,h5,e],[5,I,b,c,a,G,y],[5,I,b,c,a,j,k],[5,I,b,c,a,j,e],[5,I,b,c,c3,d,e],[5,12250072457129492480,b,c,a,f,d],[5,12259548201524832938,c,a,f,d,e],[5,12259548785631472298,c,a,f,d,e],[5,12286007253059807872,b,h,a,d,e],[5,12288259087233755784,c,D,f,d,e],[5,12294826985584066560,i,h,a,d,e],[5,12294826985584066560,i,c,a,j,e],[5,12295013902560832000,b,c,a,j,e],[5,12295014586892943360,i,h,a,d,e],[5,12295014586892943360,i,c,a,j,e],[5,12295014586892943360,b,h,a,k,d],[5,12295014586892943360,b,h,a,d,e],[5,12295014589722044576,c,a,N,d,e],[5,12295014589722044576,c,a,f,d,e],[5,12295014589722044576,c,a,e5,d,e],[5,i,i,h,a,d,e],[5,i,i,c,a,j,e],[5,i,O,h,a,d,e],[5,i,O,c,a,j,e],[5,i,z,h,a,d,e],[5,i,z,c,a,j,e],[5,i,b,h,a,j,e],[5,i,b,h,a,k,d],[5,i,b,h,a,d,e],[5,i,b,c,a,j,k],[5,i,b,c,a,j,e],[5,i,L,J,a,d,e],[5,i,L,h,a,d,e],[5,i,L,c,a,j,e],[5,i,i0,c,a,d,e],[5,i,J,h,a,d,e],[5,i,J,c,a,j,e],[5,i,J,c,a,k,d],[5,i,J,c,a,d,e],[5,i,14736002834315136128,c,a,d,e],[5,i,14753792382700879872,h,a,d,e],[5,i,14753792382700879872,c,a,j,e],[5,i,14753792382700879872,c,a,d,e],[5,i,14754017504271532032,h,a,d,e],[5,i,h,h,a,d,e],[5,i,h,A,a,d,e],[5,i,h,P,a,d,e],[5,i,h,c,a,j,e],[5,i,h,c,a,k,d],[5,i,h,c,a,d,e],[5,i,h,h3,a,d,e],[5,i,h,17215835218375274218,a,d,e],[5,i,h,17216398176918761196,a,d,e],[5,i,h,w,a,d,e],[5,i,h,b4,a,d,e],[5,i,h,C,a,d,e]]
def K_7 : List ℕ := [5,i,h,B,a,d,e]
def S_7 : List (List ℕ) := [[5,i,h,a,a,d,e],[5,i,h,a,e0,d,e],[5,i,h,a,a0,d,e],[5,i,h,a,d9,d,e],[5,i,h,a,a1,d,e],[5,i,h,a,G,d,e],[5,i,h,a,H,d,e],[5,i,h,a,f,j,e],[5,i,h,a,f,k,d],[5,i,h,a,f,d,e],[5,i,h,a,a6,d,e],[5,i,h,a,a8,d,e],[5,i,h,a,a7,d,e],[5,i,h,a,a9,d,e],[5,i,h,a,j,g,e],[5,i,h,a,j,d,e],[5,i,h,a,j,e],[5,i,h,a,k,g,d],[5,i,h,a,k,d],[5,i,h,a,k,d,e],[5,i,h,a,g,d,e],[5,i,h,a,d0,d,e],[5,i,h,a,d1,d,e],[5,i,h,a,b1,d,e],[5,i,h,a,d,d,e],[5,i,h,a,d,18446650207199275680,e],[5,i,h,a,d,p,e],[5,i,h,a,d,18446687728033582272,e],[5,i,h,a,d,T,e],[5,i,h,a,d,R,e],[5,i,h,a,d,b2,e],[5,i,h,a,d,e2,e],[5,i,h,a,d,e],[5,i,h,a,d,e,e],[5,i,h,a,d,e,18446744072277240480],[5,i,h,a,d,e,S],[5,i,h,a,d,e,18446744072849771712],[5,i,h,a,d,e,q],[5,i,h,a,d,e,Q],[5,i,h,a,d,e,b3],[5,i,h,a,d,e,e3],[5,i,h,a,d,e,l],[5,i,d4,a,f,d,e],[5,i,d4,a,g,d,e],[5,i,A,c,a,j,e],[5,i,e8,a,f,d,e],[5,i,e8,a,g,d,e],[5,i,P,c,a,j,e],[5,i,e9,a,f,d,e],[5,i,e9,a,g,d,e],[5,i,c,c,a,j,e],[5,i,c,D,f,d,e],[5,i,c,D,f4,d,e],[5,i,c,D,g,d,e],[5,i,c,a2,a,d,e],[5,i,c,17195005752266256032,a,d,e],[5,i,c,h3,a,d,e],[5,i,c,17216135479539007488,a,f,e],[5,i,c,17216135479539007488,a,g,e],[5,i,c,17216398172910256128,a,f,d],[5,i,c,17216398172910256128,a,g,d],[5,i,c,17216398176918761196,a,j,e]]
def K_8 : List ℕ := [5,i,c,E,a,f,e]
def S_8 : List (List ℕ) := [[5,i,c,E,a,g,e],[5,i,c,F,a,f,d],[5,i,c,F,a,g,d],[5,i,c,w,a,j,e],[5,i,c,b4,a,j,e],[5,i,c,C,a,G,e],[5,i,c,C,a,j,e],[5,i,c,b8,f,d,e],[5,i,c,b8,g,d,e],[5,i,c,B,a,j,e],[5,i,c,b7,g,d,e],[5,i,c,b5,f,d,e],[5,i,c,b5,g,d,e],[5,i,c,a,a,j,e],[5,i,c,a,h4,f,d],[5,i,c,a,h4,g,d],[5,i,c,a,e0,j,e],[5,i,c,a,W,f,d],[5,i,c,a,W,g,d],[5,i,c,a,a0,j,e],[5,i,c,a,18158790778715962368,d,e],[5,i,c,a,d9,d,e],[5,i,c,a,X,f,e],[5,i,c,a,X,g,e],[5,i,c,a,a1,j,e],[5,i,c,a,18370463191067066096,d,e],[5,i,c,a,G,j,e],[5,i,c,a,G,k,d],[5,i,c,a,G,d,e],[5,i,c,a,G,e,l],[5,i,c,a,M,d,e],[5,i,c,a,18374910784321932288,d,e],[5,i,c,a,18374950366740541440,d,e],[5,i,c,a,H,j,e],[5,i,c,a,N,d,e],[5,i,c,a,18374966859414896640,d,e],[5,i,c,a,f,j,k],[5,i,c,a,f,j,e],[5,i,c,a,f,k,d],[5,i,c,a,f,c4,e],[5,i,c,a,f,d2,d],[5,i,c,a,f,d3,e],[5,i,c,a,f,c5,d],[5,i,c,a,f,c6,e],[5,i,c,a,f,d,c7],[5,i,c,a,f,d,e],[5,i,c,a,f,d,c8],[5,i,c,a,f,d,18446744071704709248],[5,i,c,a,f,d,Y],[5,i,c,a,f,d,U],[5,i,c,a,f,d,y],[5,i,c,a,f,c9,e],[5,i,c,a,f,18446612686364969088,e],[5,i,c,a,f,Z,e],[5,i,c,a,f,18446650207199232000,e],[5,i,c,a,f,V,e],[5,i,c,a,f,x,e],[5,i,c,a,18374967954631622655,d,e],[5,i,c,a,18389322302273879859,d,e],[5,i,c,a,18410996206198128512,d,e],[5,i,c,a,18419722480234004480,d,e],[5,i,c,a,18419910084405537440,d,e],[5,i,c,a,18420002855699152640,d,e],[5,i,c,a,18420003542883434240,d,e],[5,i,c,a,a6,j,e],[5,i,c,a,a6,k,d]]
def K_9 : List ℕ := [5,i,c,a,a6,d,e]
def S_9 : List (List ℕ) := [[5,i,c,a,a8,j,e],[5,i,c,a,a7,d,e],[5,i,c,a,a9,j,e],[5,i,c,a,f4,d,e],[5,i,c,a,18442240474082181120,j,e],[5,i,c,a,j,j,e],[5,i,c,a,j,g2,e],[5,i,c,a,j,f5,e],[5,i,c,a,j,a5,e],[5,i,c,a,j,k],[5,i,c,a,j,k,g],[5,i,c,a,j,k,d],[5,i,c,a,j,k,e],[5,i,c,a,j,g,e],[5,i,c,a,j,18445242875265067690,e],[5,i,c,a,j,d0,e],[5,i,c,a,j,18445843354642861260,e],[5,i,c,a,j,d1,e],[5,i,c,a,j,b1,e],[5,i,c,a,j,d,e],[5,i,c,a,j,18446650207199275680,e],[5,i,c,a,j,p,e],[5,i,c,a,j,T,e],[5,i,c,a,j,R,e],[5,i,c,a,j,b2,e],[5,i,c,a,j,e2,e],[5,i,c,a,j,e],[5,i,c,a,j,e,e],[5,i,c,a,j,e,18446744072277240480],[5,i,c,a,j,e,S],[5,i,c,a,j,e,q],[5,i,c,a,j,e,Q],[5,i,c,a,j,e,b3],[5,i,c,a,j,e,18446744073708503040],[5,i,c,a,j,e,e3],[5,i,c,a,j,e,l],[5,i,c,a,g2,d,e],[5,i,c,a,18442465603381939392,d,e],[5,i,c,a,f5,d,e],[5,i,c,a,e4,d,e],[5,i,c,a,a5,d,e],[5,i,c,a,18442521541036015520,d,e],[5,i,c,a,k,a4,d],[5,i,c,a,k,g,d],[5,i,c,a,g3,d,e],[5,i,c,a,a4,d,e],[5,i,c,a,18442521884628156320,d,e],[5,i,c,a,18442521884633333760,d,e],[5,i,c,a,g,c4,e],[5,i,c,a,g,d2,d],[5,i,c,a,g,d3,e],[5,i,c,a,g,c5,d],[5,i,c,a,g,c6,e],[5,i,c,a,g,d,c7],[5,i,c,a,g,d,e],[5,i,c,a,g,d,c8],[5,i,c,a,g,d,18446744071704709248],[5,i,c,a,g,d,Y],[5,i,c,a,g,d,U],[5,i,c,a,g,d,y],[5,i,c,a,g,c9,e],[5,i,c,a,g,18446612686364969088,e],[5,i,c,a,g,Z,e]]
def K_10 : List ℕ := [5,i,c,a,g,18446650207199232000,e]
def S_10 : List (List ℕ) := [[5,i,c,a,g,V,e],[5,i,c,a,g,x,e],[5,i,c,a,18442521949057908735,d,e],[5,i,c,a,18443366322448629747,d,e],[5,i,c,b9,g,d,e],[5,i,c,g1,f,d,e],[5,i,c,g1,g,d,e],[5,i,c,h2,g,d,e],[5,i,c,c2,f,d,e],[5,i,c,c2,g,d,e],[5,i,c,e6,g,d,e],[5,i,c,e7,g,d,e],[5,i,c,g,d,18446727516357980400,e],[5,i,d5,a,f,d,e],[5,i,d5,a,g,d,e],[5,i,17216398176346229964,a,f,d,e],[5,i,17216398176346229964,a,g,d,e],[5,i,n,a,f,d,e],[5,i,n,a,g,d,e],[5,12295014589756254890,c,a,f,d,e],[5,12295014589756254890,c,a,g,d,e],[5,12295014632705272490,c,a,f,d,e],[5,12295014632705272490,c,a,g,d,e],[5,12295577548299086498,c,a,f,d,e],[5,12295577548299086498,c,a,g,d,e],[5,12297266389569809056,c,a,f,d,e],[5,12297266389569809056,c,a,g,d,e],[5,12297266423895992488,c,a,f,d,e],[5,12297266423929023136,c,a,f,d,e],[5,12297266423929023136,c,a,g,d,e],[5,d6,h,a,f,d,e],[5,d6,h,a,g,d,e],[5,d6,c,a,X,f,e],[5,d6,c,a,f,j,e],[5,d6,c,a,f,k,d],[5,d6,c,a,f,d3,e],[5,d6,c,a,f,c5,d],[5,d6,c,a,f,d,e],[5,d6,c,a,a6,d,e],[5,d6,c,a,j,g,e],[5,d6,c,a,k,g,d],[5,d6,c,a,g,d3,e],[5,d6,c,a,g,c5,d],[5,d6,c,a,g,d,e],[5,O,b,h,a,k,d],[5,O,b,c,a,g2,e],[5,O,c,d7,o,a,e],[5,O,c,o,a,f,e],[5,O,c,o,a,f,U],[5,O,c,o,a,g,e],[5,O,c,F,a,f,p],[5,O,n,a,f,p,e],[5,12297791853048793224,c,o,a,f,e],[5,12297829339522706080,c,a,f,d,e],[5,12297829339522706080,c,a,g,d,e],[5,f0,h,a,f,d,e],[5,f0,h,a,g,d,e],[5,f0,e8,a,f,d,e],[5,f0,e8,a,g,d,e],[5,f0,c,a,f,j,e],[5,f0,c,a,f,k,d],[5,f0,c,a,f,d,c7],[5,f0,c,a,f,d,e],[5,f0,c,a,a6,d,e],[5,f0,c,a,j,g,e],[5,f0,c,a,k,g,d]]
def K_11 : List ℕ := [5,f0,c,a,g,d,c7]
def S_11 : List (List ℕ) := [[5,f0,c,a,g,d,e],[5,12297829373883099816,c,a,f,d,e],[5,12297829373883099816,c,a,g,d,e],[5,z,b,h,a,k,d],[5,z,b,g4,a,f,d],[5,z,b,c,b7,g,d],[5,z,b,c,b5,g,d],[5,z,b,c,g9,f,d],[5,z,b,c,a,M,l],[5,z,b,c,a,f,h6],[5,z,b,c,a,f,x],[5,z,b,c,a,f,c1],[5,z,b,c,a,a4,x],[5,z,b,c,a,g,x],[5,z,b,f9,a,d,e],[5,z,b,n,a,f,x],[5,z,c,f7,a,f,d],[5,z,c,o,a,f,l],[5,12297829380182420138,c,a,f,d,e],[5,f2,b,g7,a,f,d],[5,f2,b,c,a,f,x],[5,f2,c,D,f,d,e],[5,f2,c,E,a,f,e],[5,f2,c,17216961134316923562,a,f,d],[5,f2,17072280789786094828,a,f,d,e],[5,f2,w,a,N,d,e],[5,12297829382304563200,c,a,f,p,e],[5,12297829382304563200,c,a,f,p,y],[5,12297829382304604320,c,a,M,d,e],[5,12297829382304604320,c,a,f,Z,e],[5,12297829382304604320,c,a,f,p,l],[5,12297829382304606890,c,a,f,d,e],[5,12297829382438824096,c,a,f,d,e],[5,12297829382439340168,c,a,f,d,e],[5,12297829382439340168,c,a,f,d,y],[5,12297829382439348392,c,a,X,f,e],[5,12297829382439348392,c,a,N,d,e],[5,12297829382439348392,c,a,18374966859364629504,d,e],[5,12297829382439348392,c,a,f,18446462602977214464,e],[5,12297829382439348392,c,a,f,d,e],[5,12297829382439348392,c,a,f,d,Y],[5,12297829382439348392,c,a,f,d,l],[5,12297829382439348392,c,a,g,d,e],[5,12297829382439348392,n,a,f,d,e],[5,f1,h,a,f,d,e],[5,f1,h,a,g,d,e],[5,f1,e9,a,f,d,e],[5,f1,e9,a,g,d,e],[5,f1,c,a,f,j,e],[5,f1,c,a,f,k,d],[5,f1,c,a,f,c6,e],[5,f1,c,a,f,d,e],[5,f1,c,a,a6,d,e],[5,f1,c,a,j,g,e],[5,f1,c,a,k,g,d],[5,f1,c,a,g,c6,e],[5,f1,c,a,g,d,e],[5,12297829382472903336,c,a,f,d,e],[5,12297829382472903336,c,a,g,d,e],[5,g6,f3,c,a,f,e],[5,g6,c,o,a,f,e],[5,g6,c,a,M,p,e],[5,g6,c,a,f,Z,e],[5,g6,c,a,f,p,e],[5,g6,c,a,g,p,e],[5,g5,A,c,a,f,e]]
def K_12 : List ℕ := [5,g5,c,h1,f,d,e]
def S_12 : List (List ℕ) := [[5,g5,c,a,N,d,e],[5,g5,c,a,18374966859414948864,d,e],[5,g5,c,a,f,i1,e],[5,g5,c,a,f,d,e],[5,g5,c,a,f,d,Y],[5,g5,c,a,f,Z,e],[5,g5,c,a,f,V,e],[5,g5,c,a,f,18446650250148939912,e],[5,g5,c,a,f,p,e],[5,g5,c,a,g,d,e],[5,g5,n,a,f,d,e],[5,12297829382473033896,c,a,f,d,e],[5,12297829382473034376,c,a,f,d,e],[5,12297829382473034400,c,a,f,d,e],[5,12297829382473034400,c,a,g,d,e],[5,b,b,h,a,k,d],[5,b,12297904438458187776,c,a,f,d],[5,b,12297917684137328640,c,a,f,d],[5,b,12297923203170304000,c,a,f,d],[5,b,12297923203170304000,c,a,g,d],[5,b,12321848576190709760,c,a,f,d],[5,b,12538212680541974016,c,a,d,e],[5,b,12610095452247822080,c,a,d,e],[5,b,12610265876550167040,c,a,d,e],[5,b,12610271371423911680,c,a,d,e],[5,b,12610271374108307200,c,a,d,e],[5,b,12610271375450504960,c,a,d,e],[5,b,12610359335038549760,c,a,d,e],[5,b,12655308057587265440,c,a,d,e],[5,b,12659337081856655360,c,a,f,e],[5,b,12659618548243496960,c,a,f,d],[5,b,13527687376419160064,c,a,f,d],[5,b,13763210471169638144,c,a,d,e],[5,b,i2,n,a,f,d],[5,b,L,J,a,k,d],[5,b,L,J,f6,d,e],[5,b,L,h,a,k,d],[5,b,L,c,X,g,e],[5,b,L,c,e5,d,e],[5,b,L,c,g,d,y],[5,b,L,d8,a,d,e],[5,b,13889313185719185648,c,g,d,e],[5,b,13902824190759727344,c,f,d,e],[5,b,14178673876397771980,a,f,d,e],[5,b,i0,c,a,f,y],[5,b,14699749188032200704,c,a,f,e],[5,b,J,h,a,k,d],[5,b,J,c,a,h4,d],[5,b,J,c,a,H,x],[5,b,J,c,a,j,k],[5,b,J,c,a,k,d],[5,b,J,c,c2,d,e],[5,b,14719114078019439820,a,f,d,e],[5,b,14719114662126079180,a,f,d,e],[5,b,14738254668489084040,D,f,d,e],[5,b,14753792382700879872,h,a,k,d],[5,b,14754013109660207296,a,M,d,e],[5,b,14754013109660207296,a,f,d,e],[5,b,14754013109660207296,a,e4,d,e],[5,b,14754017504271532032,h,a,k,d],[5,b,14754017507694136320,c,a,k,d],[5,b,h,h,a,k,d],[5,b,h,A,a,k,d],[5,b,h,P,a,k,d],[5,b,h,c,a,j,k],[5,b,h,c,a,k,d]]
def K_13 : List ℕ := [5,b,h,D,f,d,e]
def S_13 : List (List ℕ) := [[5,b,h,D,f4,d,e],[5,b,h,D,g,d,e],[5,b,h,a2,a,d,e],[5,b,h,17204013088962047680,a,d,e],[5,b,h,h3,a,d,e],[5,b,h,17215572529585455104,a,f,e],[5,b,h,17215572529585455104,a,g,e],[5,b,h,17215835214366900224,a,f,d],[5,b,h,17215835214366900224,a,g,d],[5,b,h,17215835218375274218,a,k,d],[5,b,h,E,a,f,e],[5,b,h,E,a,g,e],[5,b,h,F,a,f,d],[5,b,h,F,a,g,d],[5,b,h,w,a,k,d],[5,b,h,b4,a,k,d],[5,b,h,C,a,k,d],[5,b,h,b8,g,d,e],[5,b,h,B,a,H,d],[5,b,h,B,a,k,d],[5,b,h,b7,f,d,e],[5,b,h,b7,g,d,e],[5,b,h,b5,f,d,e],[5,b,h,b5,g,d,e],[5,b,h,a,a,k,d],[5,b,h,a,18014673391583296000,d,e],[5,b,h,a,e0,d,e],[5,b,h,a,W,f,d],[5,b,h,a,W,g,d],[5,b,h,a,a0,k,d],[5,b,h,a,h5,f,e],[5,b,h,a,h5,g,e],[5,b,h,a,d9,k,d],[5,b,h,a,X,f,e],[5,b,h,a,X,g,e],[5,b,h,a,a1,k,d],[5,b,h,a,18370463191067066096,d,e],[5,b,h,a,G,k,d],[5,b,h,a,M,d,e],[5,b,h,a,H,j,e],[5,b,h,a,H,k,d],[5,b,h,a,H,d,e],[5,b,h,a,H,d,l],[5,b,h,a,18374966857988876800,d,e],[5,b,h,a,N,d,e],[5,b,h,a,18374966859163299840,d,e],[5,b,h,a,18374966859414896640,d,e],[5,b,h,a,f,j,k],[5,b,h,a,f,j,e],[5,b,h,a,f,k,d],[5,b,h,a,f,c4,e],[5,b,h,a,f,d2,d],[5,b,h,a,f,d3,e],[5,b,h,a,f,c5,d],[5,b,h,a,f,c6,e],[5,b,h,a,f,d,c7],[5,b,h,a,f,d,e],[5,b,h,a,f,d,c8],[5,b,h,a,f,d,18446744071704709248],[5,b,h,a,f,d,Y],[5,b,h,a,f,d,18446744072849719296],[5,b,h,a,f,d,U],[5,b,h,a,f,d,y],[5,b,h,a,f,c9,e],[5,b,h,a,f,18446612686364969088,e],[5,b,h,a,f,Z,e]]
def K_14 : List ℕ := [5,b,h,a,f,V,e]
def S_14 : List (List ℕ) := [[5,b,h,a,f,x,e],[5,b,h,a,18374966859431673855,d,e],[5,b,h,a,18398892597513158485,d,e],[5,b,h,a,18410996206198128512,d,e],[5,b,h,a,a6,d,e],[5,b,h,a,a8,k,d],[5,b,h,a,18429010054955990784,d,e],[5,b,h,a,18429010875298873344,d,e],[5,b,h,a,18429010878734060736,d,e],[5,b,h,a,18429010879577128704,d,e],[5,b,h,a,a7,j,e],[5,b,h,a,a7,k,d],[5,b,h,a,a7,d,e],[5,b,h,a,a9,k,d],[5,b,h,a,f4,d,e],[5,b,h,a,18442240474082181120,k,d],[5,b,h,a,j,a5,e],[5,b,h,a,j,k],[5,b,h,a,j,k,g],[5,b,h,a,j,k,d],[5,b,h,a,j,k,e],[5,b,h,a,j,g,e],[5,b,h,a,g2,d,e],[5,b,h,a,a5,d,e],[5,b,h,a,18442521678474969024,d,e],[5,b,h,a,k,k,d],[5,b,h,a,k,g3,d],[5,b,h,a,k,f6,d],[5,b,h,a,k,a4,d],[5,b,h,a,k,g,d],[5,b,h,a,k,18445336675919506090,d],[5,b,h,a,k,d0,d],[5,b,h,a,k,18445899635035524300,d],[5,b,h,a,k,d1,d],[5,b,h,a,k,b1,d],[5,b,h,a,k,d],[5,b,h,a,k,d,d],[5,b,h,a,k,d,p],[5,b,h,a,k,d,18446687728033582272],[5,b,h,a,k,d,T],[5,b,h,a,k,d,R],[5,b,h,a,k,d,b2],[5,b,h,a,k,d,18446744009284976640],[5,b,h,a,k,d,e2],[5,b,h,a,k,d,e],[5,b,h,a,k,d,S],[5,b,h,a,k,d,18446744072849771712],[5,b,h,a,k,d,q],[5,b,h,a,k,d,Q],[5,b,h,a,k,d,b3],[5,b,h,a,k,d,e3],[5,b,h,a,k,d,l],[5,b,h,a,18442521883202071200,d,e],[5,b,h,a,g3,d,e],[5,b,h,a,f6,d,e],[5,b,h,a,e5,d,e],[5,b,h,a,a4,d,e],[5,b,h,a,18442521884630253504,d,e],[5,b,h,a,18442521884633333760,d,e],[5,b,h,a,g,c4,e],[5,b,h,a,g,d2,d],[5,b,h,a,g,d3,e],[5,b,h,a,g,c5,d]]
def K_15 : List ℕ := [5,b,h,a,g,c6,e]
def S_15 : List (List ℕ) := [[5,b,h,a,g,d,c7],[5,b,h,a,g,d,e],[5,b,h,a,g,d,c8],[5,b,h,a,g,d,18446744071704709248],[5,b,h,a,g,d,Y],[5,b,h,a,g,d,18446744072849719296],[5,b,h,a,g,d,U],[5,b,h,a,g,d,y],[5,b,h,a,g,c9,e],[5,b,h,a,g,18446612686364969088,e],[5,b,h,a,g,Z,e],[5,b,h,a,g,V,e],[5,b,h,a,g,x,e],[5,b,h,a,18442521884634382335,d,e],[5,b,h,a,18443929280992116725,d,e],[5,b,h,b9,g,d,e],[5,b,h,g1,f,d,e],[5,b,h,g1,g,d,e],[5,b,h,h2,g,d,e],[5,b,h,e6,g,d,e],[5,b,h,c3,f,d,e],[5,b,h,c3,g,d,e],[5,b,h,e7,g,d,e],[5,b,h,g,d,18446727516357980400,e],[5,b,14754017507707505868,a,f,d,e],[5,b,14754017507707505868,a,g,d,e],[5,b,14754017559246326988,a,f,d,e],[5,b,14754017559246326988,a,g,d,e],[5,b,14755143424793693380,a,f,d,e],[5,b,14755143424793693380,a,g,d,e],[5,b,14756264943834155208,a,f,d,e],[5,b,14756269307520928960,a,f,d,e],[5,b,14756269307520928960,a,g,d,e],[5,b,14756269341880143040,a,f,d,e],[5,b,14756269341880143040,a,g,d,e],[5,b,d4,a,W,f,d],[5,b,d4,a,f,j,e],[5,b,d4,a,f,k,d],[5,b,d4,a,f,c4,e],[5,b,d4,a,f,d2,d],[5,b,d4,a,f,d,e],[5,b,d4,a,a7,d,e],[5,b,d4,a,j,g,e],[5,b,d4,a,k,g,d],[5,b,d4,a,g,c4,e],[5,b,d4,a,g,d2,d],[5,b,d4,a,g,d,e],[5,b,A,c,b8,g,e],[5,b,A,c,b5,g,e],[5,b,A,c,h1,f,e],[5,b,A,c,a,N,l],[5,b,A,c,a,f,h7],[5,b,A,c,a,f,y],[5,b,A,c,a,f,c0],[5,b,A,c,a,a5,y],[5,b,A,c,a,g,y],[5,b,A,f8,a,f,e],[5,b,A,n,a,f,l],[5,b,14757170082994847744,c,a,f,e],[5,b,14757170083230646272,c,a,f,e],[5,b,14757170083281174528,c,a,f,e],[5,b,14757170083281174528,c,a,g,e],[5,b,14757245141270711500,a,f,d,e],[5,b,f3,c,a,f,y],[5,b,f3,D,f,d,e],[5,b,f3,17216923606038006988,a,f,e]]
def K_16 : List ℕ := [5,b,f3,F,a,f,d]
def S_16 : List (List ℕ) := [[5,b,14757382013288448000,a,f,d,q],[5,b,14757382013288448000,a,f,x,q],[5,b,14757382013288497344,a,N,d,e],[5,b,14757382013288497344,a,f,d,Y],[5,b,14757382013288497344,a,f,q,l],[5,b,14757382013288500428,a,f,d,e],[5,b,14757390809381521600,a,f,d,e],[5,b,14757390843741243528,a,f,d,e],[5,b,14757390843741243528,a,f,x,e],[5,b,14757390843741259976,a,W,f,d],[5,b,14757390843741259976,a,M,d,e],[5,b,14757390843741259976,a,18374961361856821760,d,e],[5,b,14757390843741259976,a,f,d,18446738550381608960],[5,b,14757390843741259976,a,f,d,e],[5,b,14757390843741259976,a,f,Z,e],[5,b,14757390843741259976,a,f,e,l],[5,b,14757390843741259976,a,g,d,e],[5,b,14757395207427247296,a,f,d,e],[5,b,14757395207427247296,a,g,d,e],[5,b,e8,a,f,j,e],[5,b,e8,a,f,k,d],[5,b,e8,a,f,d,c7],[5,b,e8,a,f,d,e],[5,b,e8,a,a7,d,e],[5,b,e8,a,j,g,e],[5,b,e8,a,k,g,d],[5,b,e8,a,g,d,c7],[5,b,e8,a,g,d,e],[5,b,14757395241787772104,a,f,d,e],[5,b,14757395241787772104,a,g,d,e],[5,b,P,c,a,g3,d],[5,b,P,d8,n,a,d],[5,b,P,E,a,f,q],[5,b,P,n,a,f,d],[5,b,P,n,a,f,V],[5,b,P,n,a,g,d],[5,b,14757395257822316680,n,a,f,d],[5,b,e9,a,f,j,e],[5,b,e9,a,f,k,d],[5,b,e9,a,f,c6,e],[5,b,e9,a,f,d,e],[5,b,e9,a,a7,d,e],[5,b,e9,a,j,g,e],[5,b,e9,a,k,g,d],[5,b,e9,a,g,c6,e],[5,b,e9,a,g,d,e],[5,b,14757395258967379144,a,f,d,e],[5,b,14757395258967379144,a,g,d,e],[5,b,g7,n,a,f,d],[5,b,g7,a,N,d,q],[5,b,g7,a,f,d,Y],[5,b,g7,a,f,d,q],[5,b,g7,a,g,d,q],[5,b,g4,g9,f,d,e],[5,b,g4,a,M,d,e],[5,b,g4,a,18374966859414940160,d,e],[5,b,g4,a,f,d,i3],[5,b,g4,a,f,d,e],[5,b,g4,a,f,d,Y],[5,b,g4,a,f,d,U],[5,b,g4,a,f,d,18446744072850540680],[5,b,g4,a,f,d,q],[5,b,g4,a,f,Z,e],[5,b,g4,a,g,d,e],[5,b,14757395258967640264,a,f,d,e],[5,b,14757395258967641224,a,f,d,e]]
def K_17 : List ℕ := [5,b,14757395258967641280,a,f,d,e]
def S_17 : List (List ℕ) := [[5,b,14757395258967641280,a,g,d,e],[5,b,c,14771525307093417984,a,f,e],[5,b,c,14844090874664635904,a,d,e],[5,b,c,14915938461998386944,a,d,e],[5,b,c,14916149565009694464,a,d,e],[5,b,c,14916149568180636672,a,d,e],[5,b,c,14916149568230969088,a,d,e],[5,b,c,14916149569036287744,a,d,e],[5,b,c,14916202344789114624,a,d,e],[5,b,c,14970193588405718976,a,d,e],[5,b,c,14974187290325090304,a,f,e],[5,b,c,14974468756711931904,a,f,d],[5,b,c,15986934256530030592,a,f,e],[5,b,c,16069088665292300032,a,d,e],[5,b,c,16204163393918124224,g,d,e],[5,b,c,16204198714651222176,g,d,e],[5,b,c,16204198715729158304,f,d,e],[5,b,c,16204198715729166528,f,d,e],[5,b,c,D,16927600440168677376,f,d],[5,b,c,D,17072020291429597184,f,e],[5,b,c,D,a2,E,e],[5,b,c,D,a2,F,d],[5,b,c,D,a2,d,e],[5,b,c,D,h3,d,e],[5,b,c,D,E,F,f],[5,b,c,D,E,f,e],[5,b,c,D,E,f4,e],[5,b,c,D,E,g,e],[5,b,c,D,F,f,d],[5,b,c,D,F,f4,d],[5,b,c,D,F,g,d],[5,b,c,D,W,f,d],[5,b,c,D,X,f,e],[5,b,c,D,18302908165848628736,d,e],[5,b,c,D,18370463191067066096,d,e],[5,b,c,D,18374123533996261376,f,e],[5,b,c,D,18374403896593350656,f,d],[5,b,c,D,M,d,e],[5,b,c,D,18374948167717285376,d,e],[5,b,c,D,N,d,e],[5,b,c,D,18374966859129744896,d,e],[5,b,c,D,f,18437736878747680768,e],[5,b,c,D,f,18438018211992567808,d],[5,b,c,D,f,18441677528422547456,e],[5,b,c,D,f,18441958921796059136,d],[5,b,c,D,f,j,e],[5,b,c,D,f,k,d],[5,b,c,D,f,i4,e],[5,b,c,D,f,d,i5],[5,b,c,D,f,d,e],[5,b,c,D,f,d,18446744069700915473],[5,b,c,D,f,d,Y],[5,b,c,D,f,d,U],[5,b,c,D,f,d,18446744073187360768],[5,b,c,D,f,d,y],[5,b,c,D,f,18446481367739863313,e],[5,b,c,D,f,Z,e],[5,b,c,D,f,V,e],[5,b,c,D,f,18446709855705038848,e],[5,b,c,D,f,x,e],[5,b,c,D,18379752007034601233,d,e],[5,b,c,D,a6,d,e],[5,b,c,D,a7,d,e],[5,b,c,D,18437736878747680768,f4,e],[5,b,c,D,18438017254212828928,d,e],[5,b,c,D,18438018211992567808,f4,d]]
def K_18 : List ℕ := [5,b,c,D,18438018216270823168,d,e]
def S_18 : List (List ℕ) := [[5,b,c,D,f4,d,e],[5,b,c,D,j,g,e],[5,b,c,D,a5,d,e],[5,b,c,D,k,g,d],[5,b,c,D,a4,d,e],[5,b,c,D,g,d,e],[5,b,c,16204198715998662896,f,d,e],[5,b,c,16204216376634700016,f,d,e],[5,b,c,16208702384077070576,f,d,e],[5,b,c,16927600440168677376,a,f,d],[5,b,c,16927600440168677376,a,f,18446720893770989568],[5,b,c,16927600440168677376,a,a7,d],[5,b,c,16927600440168677376,a,g,d],[5,b,c,17072020291429597184,a,f,e],[5,b,c,17072020291429597184,a,f,18446744073389473792],[5,b,c,17072020291429597184,a,a6,e],[5,b,c,17072020291429597184,a,g,e],[5,b,c,d7,E,a,e],[5,b,c,d7,C,a,e],[5,b,c,d7,a,d,e],[5,b,c,d7,a,d,U],[5,b,c,d7,a,e,l],[5,b,c,17149964670740785664,a,d,e],[5,b,c,d8,F,a,d],[5,b,c,d8,B,a,d],[5,b,c,d8,a,d,e],[5,b,c,d8,a,d,l],[5,b,c,d8,a,V,e],[5,b,c,17149969068753742848,a,d,e],[5,b,c,17149969068787280384,a,d,e],[5,b,c,17149969068787289088,a,d,e],[5,b,c,a2,E,F,a],[5,b,c,a2,E,a,e],[5,b,c,a2,F,a,d],[5,b,c,a2,i6,d,e],[5,b,c,a2,17361623820232876256,d,e],[5,b,c,a2,17361641480868913376,d,e],[5,b,c,a2,a,W,d],[5,b,c,a2,a,X,e],[5,b,c,a2,a,18370182884321394688,e],[5,b,c,a2,a,18370463186789859328,d],[5,b,c,a2,a,18374123533996261376,e],[5,b,c,a2,a,18374403896593350656,d],[5,b,c,a2,a,18441677528422547456,e],[5,b,c,a2,a,18441958921796059136,d],[5,b,c,a2,a,j,e],[5,b,c,a2,a,k,d],[5,b,c,a2,a,i4,e],[5,b,c,a2,a,d,i5],[5,b,c,a2,a,d,e],[5,b,c,a2,a,d,18446744069700915473],[5,b,c,a2,a,d,Y],[5,b,c,a2,a,d,U],[5,b,c,a2,a,d,y],[5,b,c,a2,a,18446481367739863313,e],[5,b,c,a2,a,Z,e],[5,b,c,a2,a,V,e],[5,b,c,a2,a,x,e],[5,b,c,a2,17433981653976478193,d,e],[5,b,c,17149969069072514816,a,d,e],[5,b,c,17149987760484974336,a,d,e],[5,b,c,17195005752266256032,a,d,e],[5,b,c,17204013088962047680,a,d,e],[5,b,c,17212757779817693184,h3,a,e],[5,b,c,17212757779817693184,a,f,e],[5,b,c,17212757779817693184,a,g,e]]
def K_19 : List ℕ := [5,b,c,g0,a,d,e]
def S_19 : List (List ℕ) := [[5,b,c,17213019463585164800,a,d,e],[5,b,c,17213020421650120704,h3,a,d],[5,b,c,17213020421650120704,a,f,d],[5,b,c,17213020421650120704,a,g,d],[5,b,c,f9,a,d,e],[5,b,c,17213020425643159040,a,d,e],[5,b,c,h3,E,a,e],[5,b,c,h3,F,a,d],[5,b,c,h3,a,j,e],[5,b,c,h3,a,k,d],[5,b,c,h3,a,d,e],[5,b,c,17215572529585455104,a,f,e],[5,b,c,17215572529585455104,a,g,e],[5,b,c,17215835214366900224,a,f,d],[5,b,c,17215835214366900224,a,g,d],[5,b,c,17216135479539007488,a,f,e],[5,b,c,17216135479539007488,a,g,e],[5,b,c,17216398172910256128,a,f,d],[5,b,c,17216398172910256128,a,g,d],[5,b,c,17216698429458874368,a,f,e],[5,b,c,E,F,a,f],[5,b,c,E,F,a,g],[5,b,c,E,i6,f,e],[5,b,c,E,17361623820232876256,f,e],[5,b,c,E,17361641480868913376,f,e],[5,b,c,E,a,W,f],[5,b,c,E,a,18302908165848628736,e],[5,b,c,E,a,18370463191067066096,e],[5,b,c,E,a,18374403896593350656,f],[5,b,c,E,a,M,e],[5,b,c,E,a,18374948167717285376,e],[5,b,c,E,a,N,e],[5,b,c,E,a,18374966859129744896,e],[5,b,c,E,a,f,18441958921796059136],[5,b,c,E,a,f,k],[5,b,c,E,a,f,i5],[5,b,c,E,a,f,e],[5,b,c,E,a,f,18446744069700915473],[5,b,c,E,a,f,Y],[5,b,c,E,a,f,U],[5,b,c,E,a,f,18446744073187360768],[5,b,c,E,a,f,y],[5,b,c,E,a,18379752007034601233,e],[5,b,c,E,a,a6,e],[5,b,c,E,a,a7,e],[5,b,c,E,a,18438017254212828928,e],[5,b,c,E,a,f4,e],[5,b,c,E,a,a5,e],[5,b,c,E,a,k,g],[5,b,c,E,a,a4,e],[5,b,c,E,a,g,e],[5,b,c,E,17433981653976478193,f,e],[5,b,c,17216698429778886656,a,f,e],[5,b,c,17216848547189524616,a,f,e],[5,b,c,17216886076041068544,a,f,l],[5,b,c,17216886076613722112,a,f,e],[5,b,c,o,a,f,y],[5,b,c,17216945682169856000,a,f,e],[5,b,c,17216956716227231744,a,f,d],[5,b,c,F,i6,f,d],[5,b,c,F,17361623820232876256,f,d],[5,b,c,F,17361641480868913376,f,d],[5,b,c,F,a,X,f],[5,b,c,F,a,18302908165848628736,d],[5,b,c,F,a,18370463191067066096,d],[5,b,c,F,a,18374123533996261376,f]]
def K_20 : List ℕ := [5,b,c,F,a,M,d]
def S_20 : List (List ℕ) := [[5,b,c,F,a,18374948167717285376,d],[5,b,c,F,a,N,d],[5,b,c,F,a,18374966859129744896,d],[5,b,c,F,a,f,18441677528422547456],[5,b,c,F,a,f,j],[5,b,c,F,a,f,i4],[5,b,c,F,a,f,d],[5,b,c,F,a,f,18446481367739863313],[5,b,c,F,a,f,Z],[5,b,c,F,a,f,V],[5,b,c,F,a,f,18446709855705038848],[5,b,c,F,a,f,x],[5,b,c,F,a,18379752007034601233,d],[5,b,c,F,a,a6,d],[5,b,c,F,a,a7,d],[5,b,c,F,a,18438018216270823168,d],[5,b,c,F,a,f4,d],[5,b,c,F,a,j,g],[5,b,c,F,a,a5,d],[5,b,c,F,a,a4,d],[5,b,c,F,a,g,d],[5,b,c,F,17433981653976478193,f,d],[5,b,c,17216961133744261256,a,f,d],[5,b,c,17216961134889533440,a,f,d],[5,b,c,n,a,f,x],[5,b,c,17216961135226388480,a,f,d],[5,b,c,17216979896165728256,a,f,d],[5,b,c,17221483504097755136,a,f,e],[5,b,c,17221746279072137216,a,f,d],[5,b,c,17222027762353630976,a,d,e],[5,b,c,17289037498524041216,a,f,e],[5,b,c,17289301304274845696,a,f,d],[5,b,c,17357120220604457184,f,d,e],[5,b,c,17357137812522066144,f,d,e],[5,b,c,i6,f,18441677528422547456,e],[5,b,c,i6,f,18441958921796059136,d],[5,b,c,i6,f,d,e],[5,b,c,i6,a6,d,e],[5,b,c,i6,a7,d,e],[5,b,c,i6,f4,d,e],[5,b,c,i6,g,d,e],[5,b,c,C,a,M,e],[5,b,c,C,a,M,y],[5,b,c,C,a,18442427395352865280,e],[5,b,c,C,a,g2,e],[5,b,c,C,e0,G,e],[5,b,c,C,W,g,d],[5,b,c,C,M,e4,e],[5,b,c,C,e4,d,e],[5,b,c,C,e4,p,e],[5,b,c,C,g,x,e],[5,b,c,17361464872083148880,g,d,e],[5,b,c,17361465559277916400,f,d,e],[5,b,c,17361553176610775200,e4,d,e],[5,b,c,17361588498421776384,g,d,e],[5,b,c,b8,f,k,d],[5,b,c,b8,a6,d,e],[5,b,c,b8,j,g,e],[5,b,c,b8,k,g,d],[5,b,c,b8,a4,d,e],[5,b,c,b8,g,d,e],[5,b,c,b8,g,p,e],[5,b,c,17361588704580255984,f,d,e],[5,b,c,17361623819963392224,f,d,e],[5,b,c,17361623820232859808,f,d,e],[5,b,c,17361623820232868032,f,d,e]]
def K_21 : List ℕ := [5,b,c,17361623820232868032,f,V,e]
def S_21 : List (List ℕ) := [[5,b,c,17361623820232876256,M,d,e],[5,b,c,17361623820232876256,18374948167717285376,d,e],[5,b,c,17361623820232876256,f,d,i5],[5,b,c,17361623820232876256,f,d,e],[5,b,c,17361623820232876256,18442521815913922528,d,e],[5,b,c,17361623820232876256,g,d,e],[5,b,c,17361641274979971264,g,d,e],[5,b,c,17361641412418924768,f,d,e],[5,b,c,B,a,N,d],[5,b,c,B,a,N,x],[5,b,c,B,a,18442521883762019328,d],[5,b,c,B,a,g3,d],[5,b,c,B,d9,H,d],[5,b,c,B,X,g,e],[5,b,c,B,N,e5,d],[5,b,c,B,e5,d,e],[5,b,c,B,e5,d,q],[5,b,c,B,g,d,y],[5,b,c,17361641477904543792,g,d,e],[5,b,c,17361641477917126896,f,d,e],[5,b,c,17361641479790919680,g,d,e],[5,b,c,b7,f,j,e],[5,b,c,b7,a7,d,e],[5,b,c,b7,j,g,e],[5,b,c,b7,a5,d,e],[5,b,c,b7,k,g,d],[5,b,c,b7,g,d,e],[5,b,c,b7,g,d,q],[5,b,c,17361641479796203760,f,d,e],[5,b,c,17361641480329937088,e5,d,e],[5,b,c,17361641480868896928,f,d,e],[5,b,c,17361641480868896928,f,d,U],[5,b,c,17361641480868905152,f,d,e],[5,b,c,17361641480868913376,N,d,e],[5,b,c,17361641480868913376,18374966859129744896,d,e],[5,b,c,17361641480868913376,f,i4,e],[5,b,c,17361641480868913376,f,d,e],[5,b,c,17361641480868913376,18442521884632350688,d,e],[5,b,c,17361641480868913376,g,d,e],[5,b,c,17361641481133158560,g,d,e],[5,b,c,17361641481137352928,f,d,e],[5,b,c,b5,a,M,e],[5,b,c,b5,a,N,d],[5,b,c,b5,G,g,e],[5,b,c,b5,H,g,d],[5,b,c,b5,a6,d,e],[5,b,c,b5,a7,d,e],[5,b,c,b5,j,g,e],[5,b,c,b5,k,g,d],[5,b,c,b5,g,d,e],[5,b,c,b5,g,d,q],[5,b,c,b5,g,d,y],[5,b,c,b5,g,p,e],[5,b,c,b5,g,x,e],[5,b,c,17361641481138340080,f,d,e],[5,b,c,17361641481138372736,f,d,e],[5,b,c,17361641481138372736,f,d,Y],[5,b,c,17361641481138372736,f,Z,e],[5,b,c,g9,M,d,e],[5,b,c,g9,18374966859414940160,d,e],[5,b,c,g9,f,d,i3],[5,b,c,g9,f,d,e],[5,b,c,g9,f,d,q],[5,b,c,g9,f,d,y],[5,b,c,g9,f,x,e],[5,b,c,g9,18442521884633399200,d,e]]
def K_22 : List ℕ := [5,b,c,g9,g,d,e]
def S_22 : List (List ℕ) := [[5,b,c,h1,N,d,e],[5,b,c,h1,18374966859414948864,d,e],[5,b,c,h1,f,i1,e],[5,b,c,h1,f,d,e],[5,b,c,h1,f,d,y],[5,b,c,h1,f,p,e],[5,b,c,h1,f,x,e],[5,b,c,h1,18442521884633399232,d,e],[5,b,c,h1,g,d,e],[5,b,c,17361641481138397408,f,d,e],[5,b,c,17361641481138401280,g,d,e],[5,b,c,17361641481138401440,f,d,e],[5,b,c,17361641481138401472,f,d,e],[5,b,c,a,17506321822738546688,f,d],[5,b,c,a,17577817557744746496,f,d],[5,b,c,a,17578661995559780352,f,d],[5,b,c,a,17578661995559780352,f,18446730828030345216],[5,b,c,a,17578661995559780352,g,d],[5,b,c,a,17578675241238921216,f,d],[5,b,c,a,17582039746819915776,f,d],[5,b,c,a,17650732843681447936,f,e],[5,b,c,a,17721664537829048320,f,e],[5,b,c,a,17723071912712929280,f,e],[5,b,c,a,17723071912712929280,f,18446744073541058560],[5,b,c,a,17723071912712929280,g,e],[5,b,c,a,17723071912881356800,f,e],[5,b,c,a,17725886662480691200,f,e],[5,b,c,a,17867750050775891968,f,e],[5,b,c,a,17868022686844715008,f,d],[5,b,c,a,18014673387388928000,f,c1],[5,b,c,a,18014673391583296000,j,e],[5,b,c,a,18080539536961568768,f,d],[5,b,c,a,h4,f,d],[5,b,c,a,h4,f,18446738511726837760],[5,b,c,a,h4,a4,d],[5,b,c,a,h4,g,d],[5,b,c,a,e0,j,e],[5,b,c,a,18084480246765060096,f,d],[5,b,c,a,18084767257870336000,M,e],[5,b,c,a,18085025544402894848,f,d],[5,b,c,a,18085043162358743040,f,d],[5,b,c,a,W,X,f],[5,b,c,a,W,18302908165009755136,d],[5,b,c,a,W,18302908165848628736,d],[5,b,c,a,W,18374123533996261376,f],[5,b,c,a,W,M,d],[5,b,c,a,W,18374961361856821760,d],[5,b,c,a,W,N,d],[5,b,c,a,W,f,j],[5,b,c,a,W,f,c4],[5,b,c,a,W,f,d],[5,b,c,a,W,f,Z],[5,b,c,a,W,f,V],[5,b,c,a,W,f,18446683364346757120],[5,b,c,a,W,f,x],[5,b,c,a,W,f,18446737480934686720],[5,b,c,a,W,f,c1],[5,b,c,a,W,a6,d],[5,b,c,a,W,a7,d],[5,b,c,a,W,j,g],[5,b,c,a,W,a5,d],[5,b,c,a,W,a4,d],[5,b,c,a,W,g,d],[5,b,c,a,W,g,c1],[5,b,c,a,18085043207599065224,f,d],[5,b,c,a,18085043208676966400,f,d]]
def K_23 : List ℕ := [5,b,c,a,18085043209350676480,f,d]
def S_23 : List (List ℕ) := [[5,b,c,a,e6,f,c1],[5,b,c,a,18085048724341391360,f,d],[5,b,c,a,18086450601666805760,f,d],[5,b,c,a,18157383378129649664,f,d],[5,b,c,a,18158513701785698304,f,c0],[5,b,c,a,18158790778715962368,k,d],[5,b,c,a,18224941796304879616,f,e],[5,b,c,a,h5,f,e],[5,b,c,a,h5,f,18446744073658171392],[5,b,c,a,h5,a5,e],[5,b,c,a,h5,g,e],[5,b,c,a,d9,k,d],[5,b,c,a,18228319496026193920,f,e],[5,b,c,a,18229445395663814656,f,e],[5,b,c,a,18229445395932512256,f,e],[5,b,c,a,X,18302815806871874048,e],[5,b,c,a,X,18302908165848628736,e],[5,b,c,a,X,18374403896593350656,f],[5,b,c,a,X,M,e],[5,b,c,a,X,N,e],[5,b,c,a,X,18374966859364629504,e],[5,b,c,a,X,f,k],[5,b,c,a,X,f,c5],[5,b,c,a,X,f,e],[5,b,c,a,X,f,Y],[5,b,c,a,X,f,18446744072244166656],[5,b,c,a,X,f,U],[5,b,c,a,X,f,y],[5,b,c,a,X,f,18446744073642442752],[5,b,c,a,X,f,c0],[5,b,c,a,X,a6,e],[5,b,c,a,X,a7,e],[5,b,c,a,X,a5,e],[5,b,c,a,X,k,g],[5,b,c,a,X,a4,e],[5,b,c,a,X,g,e],[5,b,c,a,X,g,c0],[5,b,c,a,18229445395983826944,f,e],[5,b,c,a,18229595513630263432,f,e],[5,b,c,a,18229630835441270784,f,e],[5,b,c,a,18229710309516115968,f,e],[5,b,c,a,e7,f,c0],[5,b,c,a,18229723550950883328,N,d],[5,b,c,a,18230289820863627264,f,e],[5,b,c,a,18301784464964780032,f,e],[5,b,c,a,18302815806871874048,d,e],[5,b,c,a,18302890573662580224,d,e],[5,b,c,a,18302903767802116608,d,e],[5,b,c,a,18302908165009755136,d,e],[5,b,c,a,18302908165580189184,d,e],[5,b,c,a,18302908165815073792,d,e],[5,b,c,a,18302908165848628736,18374123533996261376,e],[5,b,c,a,18302908165848628736,18374403896593350656,d],[5,b,c,a,18302908165848628736,d,e],[5,b,c,a,18369619934367842304,f,e],[5,b,c,a,18369900228246503424,f,d],[5,b,c,a,18370182884321394688,18370463191067066096,e],[5,b,c,a,18370182884321394688,f,e],[5,b,c,a,18370444568088866304,d,e],[5,b,c,a,18370458793020553968,d,e],[5,b,c,a,18370463186789859328,18370463191067066096,d],[5,b,c,a,18370463186789859328,f,d],[5,b,c,a,18370463190782897664,d,e],[5,b,c,a,18370463191033511152,d,e],[5,b,c,a,18370463191067066096,d,e],[5,b,c,a,18372997634089156608,f,e]]
def K_24 : List ℕ := [5,b,c,a,18373277979506638848,f,d]
def S_24 : List (List ℕ) := [[5,b,c,a,18373560584042708992,f,e],[5,b,c,a,18373840938049994752,f,d],[5,b,c,a,18374123533726777344,f,e],[5,b,c,a,18374123533962575872,f,e],[5,b,c,a,18374123533996261376,18374403896593350656,f],[5,b,c,a,18374123533996261376,f,e],[5,b,c,a,18374123533996261376,g,e],[5,b,c,a,18374311181083738112,f,e],[5,b,c,a,18374311181117467306,f,c0],[5,b,c,a,18374386235687829504,f,d],[5,b,c,a,18374386239730089984,f,d],[5,b,c,a,18374388447309594624,f,e],[5,b,c,a,18374399481366970368,f,d],[5,b,c,a,18374399484802891776,f,d],[5,b,c,a,18374403896593350656,f,d],[5,b,c,a,18374403896593350656,g,d],[5,b,c,a,18374403900029324492,f,c1],[5,b,c,a,18374686483094175744,N,l],[5,b,c,a,G,N,l],[5,b,c,a,G,f,18446744069431296000],[5,b,c,a,G,f,y],[5,b,c,a,G,f,c0],[5,b,c,a,G,a5,y],[5,b,c,a,G,g,y],[5,b,c,a,18374686483965542400,f,e],[5,b,c,a,18374686483965542400,18374966859430690800,e],[5,b,c,a,18374686483966525440,f,e],[5,b,c,a,18374686483966525440,g,e],[5,b,c,a,18374697479066094080,d,e],[5,b,c,a,18374697479066094080,18446473641093696010,e],[5,b,c,a,18374702972597702400,d,e],[5,b,c,a,18374702976624234240,d,e],[5,b,c,a,18374702976624295680,d,e],[5,b,c,a,18374755753182379776,d,e],[5,b,c,a,18374790937554476800,d,e],[5,b,c,a,18374873396648345600,M,l],[5,b,c,a,18374873400070932480,d,e],[5,b,c,a,18374873400641366528,d,e],[5,b,c,a,18374873400926570496,d,e],[5,b,c,a,18374873400926570496,18446650250148939912,e],[5,b,c,a,M,H,l],[5,b,c,a,M,f,y],[5,b,c,a,M,j,e],[5,b,c,a,M,18442516382781276160,d],[5,b,c,a,M,k,d],[5,b,c,a,M,18446462602775101440,e],[5,b,c,a,M,d,i5],[5,b,c,a,M,d,18446738550381608960],[5,b,c,a,M,d,e],[5,b,c,a,M,d,Y],[5,b,c,a,M,d,18446744072837171200],[5,b,c,a,M,d,U],[5,b,c,a,M,d,18446744072850540680],[5,b,c,a,M,d,y],[5,b,c,a,M,18446479160126672655,e],[5,b,c,a,M,18446612136609155072,e],[5,b,c,a,M,Z,e],[5,b,c,a,M,18446649520004464640,e],[5,b,c,a,M,i3,l],[5,b,c,a,M,V,e],[5,b,c,a,M,p,y],[5,b,c,a,M,18446687779573137408,e],[5,b,c,a,M,x,e],[5,b,c,a,M,18446742978492825600,e],[5,b,c,a,M,e,y],[5,b,c,a,M,e,l]]
def K_25 : List ℕ := [5,b,c,a,M,q,l]
def S_25 : List (List ℕ) := [[5,b,c,a,M,y],[5,b,c,a,M,Q,l],[5,b,c,a,18374873400926600960,d,e],[5,b,c,a,18374878898484719360,d,e],[5,b,c,a,18374892092624255744,d,e],[5,b,c,a,18374910784321932288,k,d],[5,b,c,a,18374914082856816384,d,e],[5,b,c,a,18374943769670773248,d,e],[5,b,c,a,18374948166861638656,d,e],[5,b,c,a,18374948167432072704,d,e],[5,b,c,a,18374948167717267968,d,e],[5,b,c,a,18374948167717276672,d,e],[5,b,c,a,18374948167717276672,V,e],[5,b,c,a,18374948167717285376,d,i5],[5,b,c,a,18374948167717285376,d,e],[5,b,c,a,18374961361856801280,d,e],[5,b,c,a,18374961361856801280,x,e],[5,b,c,a,18374961361856821760,d,18446738550381608960],[5,b,c,a,18374961361856821760,d,e],[5,b,c,a,18374961361856821760,e,l],[5,b,c,a,18374965759903333888,d,e],[5,b,c,a,H,f,18446463698244403200],[5,b,c,a,H,f,x],[5,b,c,a,H,f,c1],[5,b,c,a,H,a4,x],[5,b,c,a,H,g,x],[5,b,c,a,18374966855338036224,d,e],[5,b,c,a,18374966855338036224,d,18446744069616700428],[5,b,c,a,18374966855388368640,d,e],[5,b,c,a,18374966855388430080,d,e],[5,b,c,a,18374966856193687296,d,e],[5,b,c,a,18374966856730566400,d,e],[5,b,c,a,18374966857988876800,j,e],[5,b,c,a,18374966858072764160,d,e],[5,b,c,a,18374966858559293440,d,e],[5,b,c,a,18374966858559293440,d,18446744072850540680],[5,b,c,a,N,f,x],[5,b,c,a,N,18442240478325768192,e],[5,b,c,a,N,j,e],[5,b,c,a,N,k,d],[5,b,c,a,N,i1,l],[5,b,c,a,N,i4,e],[5,b,c,a,N,18446462602977214464,e],[5,b,c,a,N,d,18446727512315658240],[5,b,c,a,N,d,x],[5,b,c,a,N,d,e],[5,b,c,a,N,d,18446744069667229455],[5,b,c,a,N,d,18446744071696320512],[5,b,c,a,N,d,Y],[5,b,c,a,N,d,18446744072277852160],[5,b,c,a,N,d,18446744072837136384],[5,b,c,a,N,d,U],[5,b,c,a,N,d,y],[5,b,c,a,N,d,18446744073692774400],[5,b,c,a,N,d,l],[5,b,c,a,N,Z,e],[5,b,c,a,N,18446649520004499456,e],[5,b,c,a,N,V,e],[5,b,c,a,N,18446650250148939912,e],[5,b,c,a,N,p,l],[5,b,c,a,N,x],[5,b,c,a,N,x,e],[5,b,c,a,N,x,q]]
def K_26 : List ℕ := [5,b,c,a,N,R,l]
def S_26 : List (List ℕ) := [[5,b,c,a,18374966858559323904,d,e],[5,b,c,a,18374966858609643264,d,e],[5,b,c,a,18374966858844527872,d,e],[5,b,c,a,18374966859096189952,d,e],[5,b,c,a,18374966859129727488,d,e],[5,b,c,a,18374966859129727488,d,U],[5,b,c,a,18374966859129736192,d,e],[5,b,c,a,18374966859129744896,i4,e],[5,b,c,a,18374966859129744896,d,e],[5,b,c,a,18374966859364617216,d,e],[5,b,c,a,18374966859364617216,d,y],[5,b,c,a,18374966859364629504,18446462602977214464,e],[5,b,c,a,18374966859364629504,d,e],[5,b,c,a,18374966859364629504,d,l],[5,b,c,a,18374966859398184448,d,e],[5,b,c,a,18374966859414900480,d,e],[5,b,c,a,18374966859414931456,d,e],[5,b,c,a,18374966859414931456,d,Y],[5,b,c,a,18374966859414931456,Z,e],[5,b,c,a,18374966859414940160,d,e],[5,b,c,a,18374966859414948864,d,e],[5,b,c,a,18374966859414957568,d,e],[5,b,c,a,18374966859414960640,d,e],[5,b,c,a,18374966859414961152,d,e],[5,b,c,a,f,18374967885928857600,d],[5,b,c,a,f,18374967950353367040,d],[5,b,c,a,f,18378908608617185280,e],[5,b,c,a,f,18379190075004026880,d],[5,b,c,a,f,18389041707778768896,e],[5,b,c,a,f,18389323174165610496,d],[5,b,c,a,f,18398611856986931200,e],[5,b,c,a,f,18398893323373772800,d],[5,b,c,a,f,18408182006186180608,e],[5,b,c,a,f,18408462888466382848,d],[5,b,c,a,f,18422537230001766400,U],[5,b,c,a,f,18422537230001766400,y],[5,b,c,a,f,18422537230007336960,e],[5,b,c,a,f,18422724877122972330,y],[5,b,c,a,f,18422818331321958400,x],[5,b,c,a,f,18422818696394178560,d],[5,b,c,a,f,18432107379212156928,y],[5,b,c,a,f,18432107379215499264,e],[5,b,c,a,f,18432388626559008768,V],[5,b,c,a,f,18432388626559008768,x],[5,b,c,a,f,18432388629994982604,x],[5,b,c,a,f,18432388845602340864,d],[5,b,c,a,f,18437736878747680768,e],[5,b,c,a,f,18438018211992567808,d],[5,b,c,a,f,18440551628515442688,e],[5,b,c,a,f,18440833004709347328,d],[5,b,c,a,f,18441114578468995072,e],[5,b,c,a,f,18441395963252703232,d],[5,b,c,a,f,18441677528137334784,e],[5,b,c,a,f,18441677528422547456,18441958921796059136],[5,b,c,a,f,18441677528422547456,e],[5,b,c,a,f,18441940230098386944,d],[5,b,c,a,f,18441958921796059136,d],[5,b,c,a,f,18442240478325768192,e],[5,b,c,a,f,j,k],[5,b,c,a,f,j,d2],[5,b,c,a,f,j,c5],[5,b,c,a,f,j,c7],[5,b,c,a,f,j,e],[5,b,c,a,f,j,c8],[5,b,c,a,f,j,Y],[5,b,c,a,f,j,18446744072849719296]]
def K_27 : List ℕ := [5,b,c,a,f,j,U]
def S_27 : List (List ℕ) := [[5,b,c,a,f,j,y],[5,b,c,a,f,18442240478377082880,e],[5,b,c,a,f,18442390561713326208,e],[5,b,c,a,f,18442428082547589120,e],[5,b,c,a,f,18442505391958917120,e],[5,b,c,a,f,18442516382781276160,d],[5,b,c,a,f,k,c4],[5,b,c,a,f,k,d3],[5,b,c,a,f,k,c6],[5,b,c,a,f,k,d],[5,b,c,a,f,k,c9],[5,b,c,a,f,k,Z],[5,b,c,a,f,k,18446650207199232000],[5,b,c,a,f,k,V],[5,b,c,a,f,k,x],[5,b,c,a,f,18442521882629539968,d],[5,b,c,a,f,18442521883774550016,d],[5,b,c,a,f,18442521884381675520,d],[5,b,c,a,f,18442521944763924480,d],[5,b,c,a,f,18443084903306428416,e],[5,b,c,a,f,18443366318154448896,d],[5,b,c,a,f,18443647853259980800,e],[5,b,c,a,f,18443929276697804800,d],[5,b,c,a,f,18444492278190309376,e],[5,b,c,a,f,18444642395887274120,e],[5,b,c,a,f,18444773714512838656,d],[5,b,c,a,f,18444773716803487880,d],[5,b,c,a,f,18445055228143206400,e],[5,b,c,a,f,c4,d2],[5,b,c,a,f,c4,e],[5,b,c,a,f,18445242875264368640,e],[5,b,c,a,f,18445331175498055680,d],[5,b,c,a,f,18445336630106521600,d],[5,b,c,a,f,d2,d],[5,b,c,a,f,18445618178047082496,e],[5,b,c,a,f,18445618178096627712,e],[5,b,c,a,f,d3,c5],[5,b,c,a,f,d3,e],[5,b,c,a,f,18445899580059942912,d],[5,b,c,a,f,18445899583495864320,d],[5,b,c,a,f,c5,d],[5,b,c,a,f,18446181128050966528,e],[5,b,c,a,f,18446462590142906368,d],[5,b,c,a,f,18446462600737128448,e],[5,b,c,a,f,i1,y],[5,b,c,a,f,18446462602707730432,e],[5,b,c,a,f,i4,e],[5,b,c,a,f,i4,U],[5,b,c,a,f,18446462602859315200,e],[5,b,c,a,f,18446462602976428032,e],[5,b,c,a,f,18446462602977214464,e],[5,b,c,a,f,18446462602977214464,U],[5,b,c,a,f,18446462602977214464,y],[5,b,c,a,f,18446462602977214464,c0],[5,b,c,a,f,18446462603010899968,e],[5,b,c,a,f,18446462603011031040,y],[5,b,c,a,f,18446462603026628608,e],[5,b,c,a,f,c6,e],[5,b,c,a,f,c6,y],[5,b,c,a,f,18446462603027415040,e],[5,b,c,a,f,18446462603027546112,e],[5,b,c,a,f,d,18446593951717654528],[5,b,c,a,f,d,18446720889476087808],[5,b,c,a,f,d,i5],[5,b,c,a,f,d,18446730823735443456],[5,b,c,a,f,d,18446738507431936000]]
def K_28 : List ℕ := [5,b,c,a,f,d,18446738550381608960]
def S_28 : List (List ℕ) := [[5,b,c,a,f,d,18446742965607989248],[5,b,c,a,f,d,18446743996400140288],[5,b,c,a,f,d,c7],[5,b,c,a,f,d,18446744047939747840],[5,b,c,a,f,d,18446744056529682432],[5,b,c,a,f,d,e],[5,b,c,a,f,d,18446744069414584335],[5,b,c,a,f,d,18446744069414585605],[5,b,c,a,f,d,18446744069414587404],[5,b,c,a,f,d,18446744069414588689],[5,b,c,a,f,d,18446744069414619272],[5,b,c,a,f,d,18446744069414780931],[5,b,c,a,f,d,18446744069414912005],[5,b,c,a,f,d,18446744069415239690],[5,b,c,a,f,d,18446744069415370764],[5,b,c,a,f,d,18446744069415567360],[5,b,c,a,f,d,c8],[5,b,c,a,f,d,18446744069415698449],[5,b,c,a,f,d,18446744069417926656],[5,b,c,a,f,d,18446744069420154880],[5,b,c,a,f,d,18446744069423497352],[5,b,c,a,f,d,18446744069425725440],[5,b,c,a,f,d,18446744069427953664],[5,b,c,a,f,d,18446744069430312960],[5,b,c,a,f,d,18446744069431296000],[5,b,c,a,f,d,18446744069431427329],[5,b,c,a,f,d,18446744069481956356],[5,b,c,a,f,d,18446744069498471680],[5,b,c,a,f,d,18446744069498798080],[5,b,c,a,f,d,18446744069498799365],[5,b,c,a,f,d,18446744069499454735],[5,b,c,a,f,d,18446744069549328392],[5,b,c,a,f,d,18446744069615913984],[5,b,c,a,f,d,18446744069616697344],[5,b,c,a,f,d,18446744069616700428],[5,b,c,a,f,d,18446744069684072464],[5,b,c,a,f,d,18446744069699801344],[5,b,c,a,f,d,18446744069700911104],[5,b,c,a,f,d,18446744069700915473],[5,b,c,a,f,d,18446744069768287509],[5,b,c,a,f,d,18446744070223036416],[5,b,c,a,f,d,18446744070559891456],[5,b,c,a,f,d,18446744070762004480],[5,b,c,a,f,d,18446744070840647680],[5,b,c,a,f,d,18446744070846218240],[5,b,c,a,f,d,18446744070857359360],[5,b,c,a,f,d,18446744071562100736],[5,b,c,a,f,d,18446744071570456576],[5,b,c,a,f,d,18446744071570489472],[5,b,c,a,f,d,18446744071696285696],[5,b,c,a,f,d,18446744071696320512],[5,b,c,a,f,d,18446744071704709248],[5,b,c,a,f,d,18446744071705198592],[5,b,c,a,f,d,18446744071705231488],[5,b,c,a,f,d,18446744071705233408],[5,b,c,a,f,d,Y],[5,b,c,a,f,d,18446744071772605580],[5,b,c,a,f,d,18446744072098938880],[5,b,c,a,f,d,h7],[5,b,c,a,f,d,18446744072109457536],[5,b,c,a,f,d,18446744072244166656],[5,b,c,a,f,d,18446744072244201608],[5,b,c,a,f,d,18446744072635809792],[5,b,c,a,f,d,18446744072648392704],[5,b,c,a,f,d,18446744072648425600],[5,b,c,a,f,d,18446744072783134720]]
def K_29 : List ℕ := [5,b,c,a,f,d,18446744072783169672]
def S_29 : List (List ℕ) := [[5,b,c,a,f,d,18446744072837136384],[5,b,c,a,f,d,18446744072837171200],[5,b,c,a,f,d,18446744072846049280],[5,b,c,a,f,d,18446744072846084232],[5,b,c,a,f,d,18446744072849719296],[5,b,c,a,f,d,U],[5,b,c,a,f,d,18446744072850508812],[5,b,c,a,f,d,18446744072850538624],[5,b,c,a,f,d,18446744072850540544],[5,b,c,a,f,d,18446744072850540680],[5,b,c,a,f,d,18446744072853848064],[5,b,c,a,f,d,18446744073136832512],[5,b,c,a,f,d,18446744073187360768],[5,b,c,a,f,d,18446744073389473792],[5,b,c,a,f,d,18446744073441116160],[5,b,c,a,f,d,18446744073451601920],[5,b,c,a,f,d,18446744073453699072],[5,b,c,a,f,d,y],[5,b,c,a,f,d,18446744073456877696],[5,b,c,a,f,d,18446744073457827840],[5,b,c,a,f,d,18446744073541058560],[5,b,c,a,f,d,18446744073591586816],[5,b,c,a,f,d,18446744073591621768],[5,b,c,a,f,d,18446744073642442752],[5,b,c,a,f,d,18446744073655812096],[5,b,c,a,f,d,18446744073658171392],[5,b,c,a,f,d,c0],[5,b,c,a,f,18446462603027742735,e],[5,b,c,a,f,18446462603027743491,e],[5,b,c,a,f,18446462603027745290,e],[5,b,c,a,f,18446462603027747089,e],[5,b,c,a,f,18446462603027777672,e],[5,b,c,a,f,18446462615912644611,e],[5,b,c,a,f,18446462624502579205,e],[5,b,c,a,f,18446462645977415690,e],[5,b,c,a,f,18446462654567350284,e],[5,b,c,a,f,18446462667452252160,e],[5,b,c,a,f,c9,e],[5,b,c,a,f,c9,c8],[5,b,c,a,f,18446462676042186769,e],[5,b,c,a,f,18446462822071074816,e],[5,b,c,a,f,18446462968099962880,e],[5,b,c,a,f,18446463187143295112,e],[5,b,c,a,f,18446463333172183040,e],[5,b,c,a,f,18446463479201071104,e],[5,b,c,a,f,18446463633819893760,e],[5,b,c,a,f,18446463698244403200,e],[5,b,c,a,f,18446463698244403200,18446744069431296255],[5,b,c,a,f,18446463698244403455,18446744069431296000],[5,b,c,a,f,18446463698244403455,y],[5,b,c,a,f,18446463706834338049,e],[5,b,c,a,f,18446464810640933378,e],[5,b,c,a,f,18446465901562626816,e],[5,b,c,a,f,18446465914447527936,e],[5,b,c,a,f,18446465914447528707,e],[5,b,c,a,f,18446465965987136271,e],[5,b,c,a,f,18446471433480505352,e],[5,b,c,a,f,18446473598144023040,e],[5,b,c,a,f,18446473641093693440,e],[5,b,c,a,f,18446473641093696010,e],[5,b,c,a,f,18446480263933267984,e],[5,b,c,a,f,18446481294725419264,e],[5,b,c,a,f,18446481367739858944,e],[5,b,c,a,f,18446481367739863313,e],[5,b,c,a,f,18446481367739863313,18446744069700915473],[5,b,c,a,f,18446483575353053971,e]]
def K_30 : List ℕ := [5,b,c,a,f,18446500132451975168,e]
def S_30 : List (List ℕ) := [[5,b,c,a,f,18446515585744306176,e],[5,b,c,a,f,18446518678120759296,e],[5,b,c,a,f,18446518897164091392,e],[5,b,c,a,f,18446518897164104499,y],[5,b,c,a,f,18446519773337419776,e],[5,b,c,a,f,18446550907555348480,e],[5,b,c,a,f,18446603340516130816,e],[5,b,c,a,f,18446603890271911936,e],[5,b,c,a,f,18446603890271944832,e],[5,b,c,a,f,18446603890271944832,18446744071570489472],[5,b,c,a,f,18446603890271944832,Y],[5,b,c,a,f,18446612136609120256,e],[5,b,c,a,f,18446612136609155072,e],[5,b,c,a,f,18446612136609155072,18446744071696320512],[5,b,c,a,f,18446612136609155072,Y],[5,b,c,a,f,18446612686364969088,e],[5,b,c,a,f,18446612720724672512,e],[5,b,c,a,f,18446612720724672512,Y],[5,b,c,a,f,18446612720724705408,e],[5,b,c,a,f,18446612720724707328,e],[5,b,c,a,f,Z,e],[5,b,c,a,f,Z,18446744071570489472],[5,b,c,a,f,Z,18446744071696320512],[5,b,c,a,f,Z,18446744071705198592],[5,b,c,a,f,Z,Y],[5,b,c,a,f,Z,U],[5,b,c,a,f,Z,18446744072850540680],[5,b,c,a,f,Z,y],[5,b,c,a,f,Z,18446744073456877696],[5,b,c,a,f,18446614928337898122,e],[5,b,c,a,f,18446638524888186880,e],[5,b,c,a,f,18446639212082954240,e],[5,b,c,a,f,18446639212082987136,e],[5,b,c,a,f,18446639212082995360,h7],[5,b,c,a,f,18446639212082995360,y],[5,b,c,a,f,18446648042535714816,e],[5,b,c,a,f,18446648042535749768,e],[5,b,c,a,f,18446649520004464640,e],[5,b,c,a,f,18446649520004499456,e],[5,b,c,a,f,18446649520004508160,y],[5,b,c,a,f,18446650104120016896,e],[5,b,c,a,f,18446650104120051848,e],[5,b,c,a,f,18446650207199232000,e],[5,b,c,a,f,i3,x],[5,b,c,a,f,18446650249289959560,l],[5,b,c,a,f,V,i5],[5,b,c,a,f,V,18446738550381608960],[5,b,c,a,f,V,e],[5,b,c,a,f,V,Y],[5,b,c,a,f,V,18446744072109465760],[5,b,c,a,f,V,U],[5,b,c,a,f,V,y],[5,b,c,a,f,18446650250148907530,e],[5,b,c,a,f,18446650250148937856,e],[5,b,c,a,f,18446650250148939776,e],[5,b,c,a,f,18446650250148939912,e],[5,b,c,a,f,18446650250148939912,Y],[5,b,c,a,f,p,h7],[5,b,c,a,f,p,y],[5,b,c,a,f,p,c0],[5,b,c,a,f,18446650615221125120,e],[5,b,c,a,f,18446669014861021184,e],[5,b,c,a,f,18446673709260275712,e],[5,b,c,a,f,h6,e],[5,b,c,a,f,h6,18446744072648442048],[5,b,c,a,f,h6,q]]
def K_31 : List ℕ := [5,b,c,a,f,18446674533894029440,e]
def S_31 : List (List ℕ) := [[5,b,c,a,f,18446674533894045888,U],[5,b,c,a,f,18446683364346757120,e],[5,b,c,a,f,18446683364346792072,e],[5,b,c,a,f,18446709855705038848,e],[5,b,c,a,f,18446720893770989568,e],[5,b,c,a,f,18446726485818408960,e],[5,b,c,a,f,18446727173013176320,e],[5,b,c,a,f,18446727310452129792,e],[5,b,c,a,f,x,18446738550381608960],[5,b,c,a,f,x,18446742974197923840],[5,b,c,a,f,x,c7],[5,b,c,a,f,x,e],[5,b,c,a,f,x,18446744069431296255],[5,b,c,a,f,x,18446744070846240085],[5,b,c,a,f,x,Y],[5,b,c,a,f,x,18446744072648442048],[5,b,c,a,f,x,18446744072837188608],[5,b,c,a,f,x,U],[5,b,c,a,f,x,q],[5,b,c,a,f,x,y],[5,b,c,a,f,18446727516610592896,e],[5,b,c,a,f,18446727516610592896,Y],[5,b,c,a,f,R,c0],[5,b,c,a,f,18446727581035069440,e],[5,b,c,a,f,18446730828030345216,e],[5,b,c,a,f,18446736347063320576,e],[5,b,c,a,f,18446736347063355528,e],[5,b,c,a,f,18446737480934686720,e],[5,b,c,a,f,18446738211079127040,e],[5,b,c,a,f,18446738511726837760,e],[5,b,c,a,f,18446738550381608960,c1],[5,b,c,a,f,c1,e],[5,b,c,a,f,c1,q],[5,b,c,a,f,c1,Q],[5,b,c,a,18374966859414961971,d,e],[5,b,c,a,18374966859414962005,d,e],[5,b,c,a,18374966859414962160,d,e],[5,b,c,a,18374966859415158531,d,e],[5,b,c,a,18374966859416076049,d,e],[5,b,c,a,18374966859417190178,d,e],[5,b,c,a,18374966859418107696,d,e],[5,b,c,a,18374966859418304256,d,e],[5,b,c,a,18374966859418304307,d,e],[5,b,c,a,18374966859420204880,d,e],[5,b,c,a,18374966859425447840,d,e],[5,b,c,a,18374966859427545024,d,e],[5,b,c,a,18374966859430690560,d,e],[5,b,c,a,18374966859430690800,d,e],[5,b,c,a,18374966880889798405,d,e],[5,b,c,a,18374966932429405969,d,e],[5,b,c,a,18374967065573392176,d,e],[5,b,c,a,18374967151472738116,d,e],[5,b,c,a,18374967203012345680,d,e],[5,b,c,a,18374967224487182080,d,e],[5,b,c,a,18374967224487182165,d,e],[5,b,c,a,18374967546609729440,d,e],[5,b,c,a,18374967684048682944,d,e],[5,b,c,a,18374967885928857600,18374967890207113200,d],[5,b,c,a,18374967890207112960,d,e],[5,b,c,a,18374967890207113200,d,e],[5,b,c,a,18374967890222841840,d,e],[5,b,c,a,18374967950353367040,g,d],[5,b,c,a,18375248338686705409,d,e],[5,b,c,a,18379470527762857744,d,e],[5,b,c,a,18379751934020157184,d,e],[5,b,c,a,18379752007033487104,d,e]]
def K_32 : List ℕ := [5,b,c,a,18379752007034601233,d,e]
def S_32 : List (List ℕ) := [[5,b,c,a,18379752007034601233,d,18446744069700915473],[5,b,c,a,18379752007034601233,18446481367739863313,e],[5,b,c,a,18379752007036829491,d,e],[5,b,c,a,18379752299092377429,d,e],[5,b,c,a,18383974196110753568,d,e],[5,b,c,a,18388477658300219136,d,e],[5,b,c,a,18388477864455503616,d,e],[5,b,c,a,18388477864458649392,d,e],[5,b,c,a,18388477864471232496,d,e],[5,b,c,a,18388478689092370416,d,e],[5,b,c,a,18389322302273879859,k,d],[5,b,c,a,18392981532806545216,d,e],[5,b,c,a,18397484857557057280,d,e],[5,b,c,a,18397485201149198080,d,e],[5,b,c,a,18397485201154441040,d,e],[5,b,c,a,18397485201164926960,d,e],[5,b,c,a,18397485888349208560,d,e],[5,b,c,a,18398892597513158485,j,e],[5,b,c,a,18406492537850232688,d,e],[5,b,c,a,18410995656442314496,d,e],[5,b,c,a,18410996206189739776,d,e],[5,b,c,a,18410996206198128512,d,e],[5,b,c,a,18410996206198128512,d,18446744071570489472],[5,b,c,a,18410996206198128512,d,Y],[5,b,c,a,18410996206198128512,18446603890271944832,e],[5,b,c,a,18410996206198128512,Z,e],[5,b,c,a,18419910084405537440,d,e],[5,b,c,a,18420002855688666880,d,e],[5,b,c,a,18420002855699152640,j,e],[5,b,c,a,18420002855699152640,d,e],[5,b,c,a,18420002855699152640,d,h7],[5,b,c,a,18420002855699152640,d,y],[5,b,c,a,18420003405454966656,d,e],[5,b,c,a,18420003542036171904,d,e],[5,b,c,a,18420003542575148192,d,e],[5,b,c,a,18420003542883434240,k,d],[5,b,c,a,18420003542883434240,d,e],[5,b,c,a,18420003542883434240,18446639212082954240,e],[5,b,c,a,18420003542883434240,V,e],[5,b,c,a,18420003542883434240,x,e],[5,b,c,a,18420003542891822976,d,e],[5,b,c,a,18420003542893920000,d,e],[5,b,c,a,a6,18441114578468995072,e],[5,b,c,a,a6,18441395963252703232,d],[5,b,c,a,a6,j,e],[5,b,c,a,a6,k,d],[5,b,c,a,a6,d,e],[5,b,c,a,a6,d,18446744071570489472],[5,b,c,a,a6,d,Y],[5,b,c,a,a6,d,h7],[5,b,c,a,a6,d,U],[5,b,c,a,a6,d,y],[5,b,c,a,a6,18446603890271944832,e],[5,b,c,a,a6,Z,e],[5,b,c,a,a6,18446639212082954240,e],[5,b,c,a,a6,V,e],[5,b,c,a,a6,x,e],[5,b,c,a,18420003542899163120,d,e],[5,b,c,a,18420003886491303920,d,e],[5,b,c,a,18424507211241815984,d,e],[5,b,c,a,18428917146223422080,d,e],[5,b,c,a,18428987789845523136,d,e],[5,b,c,a,18429010054943407872,d,e],[5,b,c,a,18429010054955990784,j,e],[5,b,c,a,18429010054955990784,d,e],[5,b,c,a,18429010054955990784,d,18446744072648392704]]
def K_33 : List ℕ := [5,b,c,a,18429010054955990784,d,U]
def S_33 : List (List ℕ) := [[5,b,c,a,18429010054955990784,d,y],[5,b,c,a,18429010604711804800,d,e],[5,b,c,a,18429010878734060736,d,e],[5,b,c,a,18429010879577128704,k,d],[5,b,c,a,18429010879577128704,d,e],[5,b,c,a,18429010879577128704,h6,e],[5,b,c,a,18429010879577128704,x,e],[5,b,c,a,18429010879585517440,d,e],[5,b,c,a,18429010879589711616,d,e],[5,b,c,a,a7,18440551628515442688,e],[5,b,c,a,a7,18440833004709347328,d],[5,b,c,a,a7,j,e],[5,b,c,a,a7,k,d],[5,b,c,a,a7,d,e],[5,b,c,a,a7,d,18446744071570489472],[5,b,c,a,a7,d,Y],[5,b,c,a,a7,d,18446744072648392704],[5,b,c,a,a7,d,U],[5,b,c,a,a7,d,y],[5,b,c,a,a7,18446603890271944832,e],[5,b,c,a,a7,Z,e],[5,b,c,a,a7,V,e],[5,b,c,a,a7,h6,e],[5,b,c,a,a7,x,e],[5,b,c,a,18429010879592857584,d,e],[5,b,c,a,18429011085748142064,d,e],[5,b,c,a,18433514547937607632,d,e],[5,b,c,a,18437736878747680768,f4,e],[5,b,c,a,18438017254212828928,d,e],[5,b,c,a,18438017941407596448,d,e],[5,b,c,a,18438018078846549952,d,e],[5,b,c,a,18438018211992567808,f4,d],[5,b,c,a,18438018216270823168,d,e],[5,b,c,a,18438018216281309088,d,e],[5,b,c,a,18438018216283406272,d,e],[5,b,c,a,f4,d,e],[5,b,c,a,18441677528422547456,g,e],[5,b,c,a,18441958921796059136,g,d],[5,b,c,a,18442240478325768192,e5,e],[5,b,c,a,j,18442427395352865280,e],[5,b,c,a,j,g2,e],[5,b,c,a,j,e4,e],[5,b,c,a,j,18442520853825519360,e],[5,b,c,a,j,a5,k],[5,b,c,a,j,a5,e],[5,b,c,a,j,a5,y],[5,b,c,a,j,18442521541036015520,e],[5,b,c,a,j,18442521678474969024,e],[5,b,c,a,j,k,a4],[5,b,c,a,j,k,g],[5,b,c,a,j,18442521883202071200,e],[5,b,c,a,j,g3,e],[5,b,c,a,j,a4,e],[5,b,c,a,j,18442521884633399040,e],[5,b,c,a,j,g,d2],[5,b,c,a,j,g,c5],[5,b,c,a,j,g,c7],[5,b,c,a,j,g,e],[5,b,c,a,j,g,c8],[5,b,c,a,j,g,Y],[5,b,c,a,j,g,18446744072849719296],[5,b,c,a,j,g,U],[5,b,c,a,j,g,y],[5,b,c,a,j,18443929280992116725,e],[5,b,c,a,18442240478377082880,g,e],[5,b,c,a,18442256971050520320,d,e]]
def K_34 : List ℕ := [5,b,c,a,18442390561713326208,g,e]
def S_34 : List (List ℕ) := [[5,b,c,a,18442427395352865280,d,e],[5,b,c,a,18442428082531904000,d,e],[5,b,c,a,18442428082547589120,g,e],[5,b,c,a,g2,k,d],[5,b,c,a,g2,d,e],[5,b,c,a,g2,T,e],[5,b,c,a,g2,e,l],[5,b,c,a,18442465603381939392,k,d],[5,b,c,a,18442503124216245984,d,e],[5,b,c,a,18442505391958917120,g,e],[5,b,c,a,18442516382781276160,e4,d],[5,b,c,a,18442516387059509760,d,e],[5,b,c,a,e4,d,e],[5,b,c,a,e4,e,l],[5,b,c,a,18442520785121771248,d,e],[5,b,c,a,18442520852982451200,d,e],[5,b,c,a,18442520853790903296,d,e],[5,b,c,a,18442520853825519360,k,d],[5,b,c,a,18442520853825519360,d,e],[5,b,c,a,18442520853825519360,d,y],[5,b,c,a,18442520853825519360,x,e],[5,b,c,a,18442520853836005120,d,e],[5,b,c,a,18442520853838102272,d,e],[5,b,c,a,a5,k,d],[5,b,c,a,a5,c4,e],[5,b,c,a,a5,d3,e],[5,b,c,a,a5,c6,e],[5,b,c,a,a5,d,e],[5,b,c,a,a5,d,Y],[5,b,c,a,a5,d,h7],[5,b,c,a,a5,d,18446744072648392704],[5,b,c,a,a5,d,U],[5,b,c,a,a5,d,18446744073441116160],[5,b,c,a,a5,d,y],[5,b,c,a,a5,18446463698244403455,e],[5,b,c,a,a5,Z,e],[5,b,c,a,a5,V,e],[5,b,c,a,a5,p,y],[5,b,c,a,a5,x,e],[5,b,c,a,18442520853841248240,d,e],[5,b,c,a,18442521059999678256,d,e],[5,b,c,a,18442521197438631760,d,e],[5,b,c,a,18442521403597062016,d,e],[5,b,c,a,18442521403597062016,Z,e],[5,b,c,a,18442521541020286720,d,e],[5,b,c,a,18442521541030772640,d,e],[5,b,c,a,18442521541036015360,d,e],[5,b,c,a,18442521541036015360,V,e],[5,b,c,a,18442521541036015520,d,e],[5,b,c,a,18442521678459240192,d,e],[5,b,c,a,18442521678471823296,d,e],[5,b,c,a,18442521678474968832,d,e],[5,b,c,a,18442521678474969024,d,e],[5,b,c,a,18442521815913922528,d,e],[5,b,c,a,k,18442521883762019328,d],[5,b,c,a,k,g3,d],[5,b,c,a,k,e5,d],[5,b,c,a,k,a4,d],[5,b,c,a,k,a4,x],[5,b,c,a,k,18442521884628156320,d],[5,b,c,a,k,18442521884630253504,d],[5,b,c,a,k,18442521884633399040,d],[5,b,c,a,k,g,c4],[5,b,c,a,k,g,d3],[5,b,c,a,k,g,c6],[5,b,c,a,k,g,d]]
def K_35 : List ℕ := [5,b,c,a,k,g,c9]
def S_35 : List (List ℕ) := [[5,b,c,a,k,g,Z],[5,b,c,a,k,g,18446650207199232000],[5,b,c,a,k,g,V],[5,b,c,a,k,g,x],[5,b,c,a,k,18443366322448629747,d],[5,b,c,a,18442521880591077120,d,e],[5,b,c,a,18442521882629539968,g,d],[5,b,c,a,18442521883762019328,d,e],[5,b,c,a,18442521883774550016,g,d],[5,b,c,a,g3,d,e],[5,b,c,a,g3,d,S],[5,b,c,a,g3,d,l],[5,b,c,a,18442521884347133664,d,e],[5,b,c,a,18442521884381675520,g,d],[5,b,c,a,e5,d,e],[5,b,c,a,e5,d,l],[5,b,c,a,18442521884616621808,d,e],[5,b,c,a,a4,d2,d],[5,b,c,a,a4,c5,d],[5,b,c,a,a4,d,c7],[5,b,c,a,a4,d,e],[5,b,c,a,a4,d,18446744069431296255],[5,b,c,a,a4,d,Y],[5,b,c,a,a4,d,U],[5,b,c,a,a4,d,y],[5,b,c,a,a4,Z,e],[5,b,c,a,a4,18446639212082954240,e],[5,b,c,a,a4,V,e],[5,b,c,a,a4,h6,e],[5,b,c,a,a4,18446726485818408960,e],[5,b,c,a,a4,x,e],[5,b,c,a,a4,x,q],[5,b,c,a,18442521884617670640,d,e],[5,b,c,a,18442521884620816176,d,e],[5,b,c,a,18442521884622913360,d,e],[5,b,c,a,18442521884626059136,d,e],[5,b,c,a,18442521884626059136,d,Y],[5,b,c,a,18442521884628156160,d,e],[5,b,c,a,18442521884628156320,d,e],[5,b,c,a,18442521884630253312,d,e],[5,b,c,a,18442521884630253312,d,U],[5,b,c,a,18442521884630253504,d,e],[5,b,c,a,18442521884632350688,d,e],[5,b,c,a,18442521884633377440,d,e],[5,b,c,a,18442521884633386176,d,e],[5,b,c,a,18442521884633398000,d,e],[5,b,c,a,18442521884633398512,d,e],[5,b,c,a,18442521884633399040,d,e],[5,b,c,a,18442521884633399040,d,y],[5,b,c,a,18442521884633399040,x,e],[5,b,c,a,18442521884633399200,d,e],[5,b,c,a,18442521884633399232,d,e],[5,b,c,a,g,18442521944763924480,d],[5,b,c,a,g,18443084903306428416,e],[5,b,c,a,g,18443366318154448896,d],[5,b,c,a,g,18443647853259980800,e],[5,b,c,a,g,18443929276697804800,d],[5,b,c,a,g,18444492278190309376,e],[5,b,c,a,g,18444642395887274120,e],[5,b,c,a,g,18444773714512838656,d],[5,b,c,a,g,18444773716803487880,d],[5,b,c,a,g,18445055228143206400,e],[5,b,c,a,g,c4,d2],[5,b,c,a,g,c4,e],[5,b,c,a,g,18445242875264368640,e],[5,b,c,a,g,18445336630106521600,d]]
def K_36 : List ℕ := [5,b,c,a,g,d2,d]
def S_36 : List (List ℕ) := [[5,b,c,a,g,18445618178096627712,e],[5,b,c,a,g,d3,c5],[5,b,c,a,g,d3,e],[5,b,c,a,g,18445899580059942912,d],[5,b,c,a,g,18445899583495864320,d],[5,b,c,a,g,c5,d],[5,b,c,a,g,18446181128050966528,e],[5,b,c,a,g,18446462590142906368,d],[5,b,c,a,g,i4,e],[5,b,c,a,g,18446462602977214464,e],[5,b,c,a,g,c6,e],[5,b,c,a,g,18446462603027415040,e],[5,b,c,a,g,18446462603027546112,e],[5,b,c,a,g,d,i5],[5,b,c,a,g,d,18446738550381608960],[5,b,c,a,g,d,c7],[5,b,c,a,g,d,18446744047939747840],[5,b,c,a,g,d,18446744056529682432],[5,b,c,a,g,d,e],[5,b,c,a,g,d,18446744069414584335],[5,b,c,a,g,d,18446744069414780931],[5,b,c,a,g,d,18446744069414912005],[5,b,c,a,g,d,18446744069415239690],[5,b,c,a,g,d,18446744069415370764],[5,b,c,a,g,d,18446744069415567360],[5,b,c,a,g,d,c8],[5,b,c,a,g,d,18446744069431296000],[5,b,c,a,g,d,18446744069498799365],[5,b,c,a,g,d,18446744069616700428],[5,b,c,a,g,d,18446744069700915473],[5,b,c,a,g,d,18446744070846218240],[5,b,c,a,g,d,18446744071570489472],[5,b,c,a,g,d,18446744071696320512],[5,b,c,a,g,d,18446744071704709248],[5,b,c,a,g,d,18446744071705198592],[5,b,c,a,g,d,Y],[5,b,c,a,g,d,h7],[5,b,c,a,g,d,18446744072648392704],[5,b,c,a,g,d,18446744072837136384],[5,b,c,a,g,d,18446744072849719296],[5,b,c,a,g,d,U],[5,b,c,a,g,d,18446744072850540680],[5,b,c,a,g,d,18446744073441116160],[5,b,c,a,g,d,y],[5,b,c,a,g,d,c0],[5,b,c,a,g,18446462603027742735,e],[5,b,c,a,g,18446462615912644611,e],[5,b,c,a,g,18446462624502579205,e],[5,b,c,a,g,18446462645977415690,e],[5,b,c,a,g,18446462654567350284,e],[5,b,c,a,g,18446462667452252160,e],[5,b,c,a,g,c9,e],[5,b,c,a,g,c9,c8],[5,b,c,a,g,18446463698244403200,e],[5,b,c,a,g,18446465914447528707,e],[5,b,c,a,g,18446473641093696010,e],[5,b,c,a,g,18446481367739863313,e],[5,b,c,a,g,18446518897164091392,e],[5,b,c,a,g,18446603890271944832,e],[5,b,c,a,g,18446612136609155072,e],[5,b,c,a,g,18446612686364969088,e],[5,b,c,a,g,18446612720724672512,e],[5,b,c,a,g,Z,e],[5,b,c,a,g,Z,Y],[5,b,c,a,g,18446639212082954240,e],[5,b,c,a,g,18446649520004464640,e]]
def K_37 : List ℕ := [5,b,c,a,g,18446650207199232000,e]
def S_37 : List (List ℕ) := [[5,b,c,a,g,V,e],[5,b,c,a,g,18446650250148939912,e],[5,b,c,a,g,p,y],[5,b,c,a,g,h6,e],[5,b,c,a,g,18446726485818408960,e],[5,b,c,a,g,x,e],[5,b,c,a,g,x,q],[5,b,c,a,g,c1,e],[5,b,c,a,18442521884633595891,d,e],[5,b,c,a,18442521906108235765,d,e],[5,b,c,a,18442803363905142769,d,e],[5,b,c,17361641481138402291,f,d,e],[5,b,c,17361641481138402805,f,d,e],[5,b,c,17361641481138405360,f,d,e],[5,b,c,17361641481138405375,g,d,e],[5,b,c,17361641481139384575,g,d,e],[5,b,c,17361641481155244529,f,d,e],[5,b,c,17361641481222288880,f,d,e],[5,b,c,17361641481222616565,g,d,e],[5,b,c,17361641481339731184,f,d,e],[5,b,c,17361641481340517628,g,d,e],[5,b,c,17361641545562910975,g,d,e],[5,b,c,17361642584944996849,f,d,e],[5,b,c,17361644779673285616,f,d,e],[5,b,c,17361644792558187507,g,d,e],[5,b,c,17361652476254681840,f,d,e],[5,b,c,17361652519204354810,g,d,e],[5,b,c,17361922960410145009,f,d,e],[5,b,c,17362485918953631987,g,d,e],[5,b,c,17363048877497118965,g,d,e],[5,b,c,17364456273855836410,g,d,e],[5,b,c,17365019232399323388,g,d,e],[5,b,c,17365863605790044400,g,d,e],[5,b,c,17365863670213570800,g,d,e],[5,b,c,b9,j,g,e],[5,b,c,b9,k,g,d],[5,b,c,b9,g,d,e],[5,b,c,b9,g,d,c8],[5,b,c,b9,g,c9,e],[5,b,c,17433700174704734704,f,d,e],[5,b,c,17433980550169882864,f,d,e],[5,b,c,17433981653959635184,f,d,e],[5,b,c,17433981653976478193,f,d,e],[5,b,c,17433981653976478193,f,d,18446744069700915473],[5,b,c,17433981653976478193,f,18446481367739863313,e],[5,b,c,17433981653976478193,18379752007034601233,d,e],[5,b,c,17433981653976478193,g,d,e],[5,b,c,17433981653976478193,18442803363905142769,d,e],[5,b,c,17577817561787068656,f,d,e],[5,b,c,17578661999602102512,g,d,e],[5,b,c,17721929451411927280,f,d,e],[5,b,c,17723336826295808240,g,d,e],[5,b,c,17938102233576042736,f,d,e],[5,b,c,17938111029534847216,f,d,e],[5,b,c,g1,f,d,e],[5,b,c,g1,f,d,18446744071696320512],[5,b,c,g1,f,d,Y],[5,b,c,g1,f,18446612136609155072,e],[5,b,c,g1,f,Z,e],[5,b,c,g1,g,d,e],[5,b,c,17940354033390252272,g,d,e],[5,b,c,17940362863708270832,g,d,e],[5,b,c,h2,j,g,e],[5,b,c,h2,k,g,d],[5,b,c,h2,g,d,e],[5,b,c,h2,g,d,Y]]
def K_38 : List ℕ := [5,b,c,h2,g,Z,e]
def S_38 : List (List ℕ) := [[5,b,c,18082217421517680880,f,d,e],[5,b,c,h4,c2,f,d],[5,b,c,c2,W,f,d],[5,b,c,c2,f,k,d],[5,b,c,c2,f,d,e],[5,b,c,c2,f,d,l],[5,b,c,c2,f,18446649520004464640,e],[5,b,c,c2,f,V,e],[5,b,c,c2,k,g,d],[5,b,c,c2,g,d,e],[5,b,c,18082228416768178416,N,d,e],[5,b,c,18082228416768178416,f,d,e],[5,b,c,e0,d9,d,e],[5,b,c,e0,X,f,e],[5,b,c,e0,f,d,y],[5,b,c,18085032171284787440,g,d,e],[5,b,c,W,e6,g,d],[5,b,c,W,d9,f,d],[5,b,c,W,a1,g,d],[5,b,c,W,f,f6,d],[5,b,c,W,g,d,Q],[5,b,c,e6,j,g,e],[5,b,c,e6,k,g,d],[5,b,c,e6,g,d,e],[5,b,c,e6,g,d,l],[5,b,c,e6,g,V,e],[5,b,c,18085043209485482232,g,d,e],[5,b,c,a0,X,g,e],[5,b,c,a0,e5,d,e],[5,b,c,a0,g,d,y],[5,b,c,h5,c3,f,e],[5,b,c,18226332609593536752,f,d,e],[5,b,c,c3,X,f,e],[5,b,c,c3,f,j,e],[5,b,c,c3,f,d,e],[5,b,c,c3,f,d,18446744072837136384],[5,b,c,c3,f,d,U],[5,b,c,c3,f,e,l],[5,b,c,c3,j,g,e],[5,b,c,c3,g,d,e],[5,b,c,18226341405887887600,M,d,e],[5,b,c,18226341405887887600,f,d,e],[5,b,c,d9,f,x,e],[5,b,c,X,e7,g,e],[5,b,c,X,f,f5,e],[5,b,c,X,g,R,e],[5,b,c,18229710309314064624,g,d,e],[5,b,c,e7,j,g,e],[5,b,c,e7,k,g,d],[5,b,c,e7,g,d,e],[5,b,c,e7,g,d,U],[5,b,c,e7,g,e,l],[5,b,c,18229719139968940280,g,d,e],[5,b,c,a1,e4,d,e],[5,b,c,a1,g,x,e],[5,b,c,G,f,f5,y],[5,b,c,M,18442516386823598320,d,e],[5,b,c,H,f,f6,x],[5,b,c,N,18442505391908647152,d,e],[5,b,c,f,j,18442505391707320560,e],[5,b,c,f,18442505391707320560,k,d],[5,b,c,f,18442505391707320560,d,e],[5,b,c,f,18442505391908647152,d,e],[5,b,c,f,f5,d,y],[5,b,c,f,f5,Q,l],[5,b,c,f,18442516386823598320,d,e]]
def K_39 : List ℕ := [5,b,c,f,f6,x,e]
def S_39 : List (List ℕ) := [[5,b,c,f,f6,R,l],[5,b,c,j,18442505391707320560,g,e],[5,b,c,j,g,18446727516357980400,e],[5,b,c,18442505391707320560,k,g,d],[5,b,c,18442505391707320560,g,d,e],[5,b,c,e4,d,e,Q],[5,b,c,k,g,d,18446727516357980400],[5,b,c,e5,d,R,e],[5,b,c,g,d,18446727516357980400,e],[5,b,c,g,d,18446727516560093424,e],[5,b,c,g,d,R,y],[5,b,c,g,d,18446738554423931120,e],[5,b,c,g,x,e,Q],[5,b,c,g,R,Q,l],[5,b,14757395258967645661,a,f,d,e],[5,b,14757395258967837903,a,f,d,e],[5,b,14757395258967837903,a,g,d,e],[5,b,14757395271852543183,a,f,d,e],[5,b,14757395271852543183,a,g,d,e],[5,b,14757396362774236621,a,f,d,e],[5,b,14757398570387426508,a,f,d,e],[5,b,14757432788391873740,a,f,d,e],[5,b,14757676738239384781,a,f,d,e],[5,b,14757676738239384781,a,g,d,e],[5,b,14757958217511128270,a,f,d,e],[5,b,14757958217511128270,a,g,d,e],[5,b,14758239683897969868,a,f,d,e],[5,b,14758239683897969868,a,g,d,e],[5,b,14758239696782675148,a,f,d,e],[5,b,14758239696782675148,a,g,d,e],[5,b,d5,a,f,j,e],[5,b,d5,a,f,k,d],[5,b,d5,a,f,d,e],[5,b,d5,a,f,d,c8],[5,b,d5,a,f,c9,e],[5,b,d5,a,j,g,e],[5,b,d5,a,k,g,d],[5,b,d5,a,g,d,e],[5,b,d5,a,g,d,c8],[5,b,d5,a,g,c9,e],[5,b,d5,b9,g,d,e],[5,b,14766965408178031820,a,f,d,e],[5,b,14766965554204691660,a,f,d,e],[5,b,14771750701826559231,a,a7,d,e],[5,b,14902075604610108620,a,f,d,e],[5,b,16204198711956340736,n,a,f,d],[5,b,16204198715190198464,d8,a,d,e],[5,b,D,f8,f,d,e],[5,b,D,i7,f,d,e],[5,b,D,a2,d,e,q],[5,b,D,E,f,e,q],[5,b,D,F,n,f,d],[5,b,D,n,f,d,e],[5,b,16927600440168677376,n,a,f,d],[5,b,17063238268718206156,a,f,d,e],[5,b,17063273452553424076,a,f,d,e],[5,b,17072020291429597184,f8,a,f,e],[5,b,17072245467436076236,a,f,d,e],[5,b,f8,E,a,f,e],[5,b,f8,a,X,f,e],[5,b,f8,a,f,d,e],[5,b,f8,a,f,d,h7],[5,b,f8,a,f,d,y],[5,b,f8,a,f,18446639212082995360,e],[5,b,f8,a,f,p,e],[5,b,f8,a,18420002855699152640,d,e]]
def K_40 : List ℕ := [5,b,f8,a,a6,d,e]
def S_40 : List (List ℕ) := [[5,b,f8,a,a5,d,e],[5,b,f8,a,g,d,e],[5,b,i7,F,a,f,d],[5,b,i7,a,f,d,e],[5,b,i7,a,f,18446639212082954240,e],[5,b,i7,a,f,V,e],[5,b,i7,a,f,x,e],[5,b,i7,a,18420003542883434240,d,e],[5,b,i7,a,a6,d,e],[5,b,i7,a,a4,d,e],[5,b,i7,a,g,d,e],[5,b,17072280789786086604,a,f,d,e],[5,b,17072280789786094828,a,f,d,Y],[5,b,17072280789786094828,a,f,Z,e],[5,b,d8,g8,a,d,e],[5,b,d8,F,n,a,d],[5,b,d8,n,B,a,d],[5,b,d8,n,a,d,e],[5,b,d8,n,a,d,S],[5,b,d8,n,a,d,l],[5,b,d8,n,a,V,e],[5,b,a2,g8,a,d,e],[5,b,a2,F,n,a,d],[5,b,a2,n,a,d,e],[5,b,17207353456257191116,a,f,d,e],[5,b,g8,F,a,f,d],[5,b,g8,B,a,f,d],[5,b,g8,a,N,d,e],[5,b,g8,a,f,d,e],[5,b,g8,a,f,d,l],[5,b,g8,a,f,18446649520004464640,e],[5,b,g8,a,f,V,e],[5,b,g8,a,g,d,e],[5,b,g8,c2,f,d,e],[5,b,f9,n,a,d,e],[5,b,f9,a,f,d,e],[5,b,f9,a,g,d,e],[5,b,f9,a,d,e],[5,b,h3,a,d,e,q],[5,b,17215835217802087616,a,f,d,e],[5,b,17215835217802087616,a,g,d,e],[5,b,17216398176346229964,a,f,k,d],[5,b,17216398176346229964,a,f,d,e],[5,b,17216398176346229964,a,k,g,d],[5,b,17216398176346229964,a,g,d,e],[5,b,17216698428919906304,n,a,f,l],[5,b,E,17216923605465353420,a,f,e],[5,b,E,F,n,a,f],[5,b,E,F,a,f,q],[5,b,E,n,a,f,e],[5,b,17216923605465353420,F,a,f,d],[5,b,17216923605465353420,a,f,d,e],[5,b,17216923605465353420,a,f,V,e],[5,b,17216923605465353420,a,g,d,e],[5,b,17216923606004321484,a,f,d,e],[5,b,17216923606038006988,a,N,d,e],[5,b,17216958927276395724,a,f,d,e],[5,b,17216960988860697804,a,f,d,e],[5,b,F,n,a,f,d],[5,b,F,n,a,f,V],[5,b,F,n,a,g,d],[5,b,17216961133744261256,n,a,f,d],[5,b,17216961134316923562,n,a,f,d],[5,b,17216961134889533440,n,a,f,d]]
def K_41 : List ℕ := [5,b,n,17361623820232868032,f,d,e]
def S_41 : List (List ℕ) := [[5,b,n,B,a,f,d],[5,b,n,B,a,f,V],[5,b,n,B,a,f,x],[5,b,n,B,a,a4,d],[5,b,n,B,a,g,d],[5,b,n,b7,a,f,d],[5,b,n,b5,a,f,d],[5,b,n,a,W,f,d],[5,b,n,a,18085043208171727530,f,d],[5,b,n,a,X,f,e],[5,b,n,a,18229723550950883328,f,d],[5,b,n,a,18302908165815073792,d,e],[5,b,n,a,18370463191033511152,d,e],[5,b,n,a,18374123533962575872,f,e],[5,b,n,a,18374403896593350656,f,d],[5,b,n,a,G,f,l],[5,b,n,a,M,d,e],[5,b,n,a,18374948167717276672,d,e],[5,b,n,a,N,d,e],[5,b,n,a,f,18432388626559008768,d],[5,b,n,a,f,18441958921796059136,d],[5,b,n,a,f,j,e],[5,b,n,a,f,k,d],[5,b,n,a,f,d,18446687775278235648],[5,b,n,a,f,d,18446687779573137408],[5,b,n,a,f,d,i5],[5,b,n,a,f,d,18446725308997369856],[5,b,n,a,f,d,18446727512315658240],[5,b,n,a,f,d,x],[5,b,n,a,f,d,e],[5,b,n,a,f,d,18446744069667229455],[5,b,n,a,f,d,18446744070273577779],[5,b,n,a,f,d,Y],[5,b,n,a,f,d,18446744072109465760],[5,b,n,a,f,d,18446744072266754560],[5,b,n,a,f,d,18446744072277852160],[5,b,n,a,f,d,S],[5,b,n,a,f,d,U],[5,b,n,a,f,d,y],[5,b,n,a,f,d,18446744073692774400],[5,b,n,a,f,d,l],[5,b,n,a,f,d,18446744073709529770],[5,b,n,a,f,18446612720724672512,e],[5,b,n,a,f,Z,e],[5,b,n,a,f,18446639212082954240,e],[5,b,n,a,f,18446649520004464640,e],[5,b,n,a,f,V,e],[5,b,n,a,f,V,S],[5,b,n,a,f,V,l],[5,b,n,a,f,18446650250148939912,e],[5,b,n,a,f,p,l],[5,b,n,a,f,x],[5,b,n,a,f,x,e],[5,b,n,a,f,R,l],[5,b,n,a,18379752007036829491,d,e],[5,b,n,a,18420003542883434240,d,e],[5,b,n,a,a6,d,e],[5,b,n,a,a7,d,e],[5,b,n,a,18438018216283406272,d,e],[5,b,n,a,j,g,e],[5,b,n,a,a5,d,e],[5,b,n,a,k,g,d],[5,b,n,a,a4,d,e],[5,b,n,a,g,d,e]]
def K_42 : List ℕ := [5,b,n,a,g,d,S]
def S_42 : List (List ℕ) := [[5,b,n,a,g,d,l],[5,b,n,a,g,V,e],[5,b,n,c2,f,d,e],[5,b,n,e6,g,d,e],[5,b,17216961135428553932,a,f,d,e],[5,b,17216961135428553932,a,f,d,y],[5,b,17216961135462187008,a,f,d,q],[5,b,17216961135462230698,a,f,d,q],[5,b,w,a,f,d,18446744072850540680],[5,b,w,a,f,x,q],[5,b,w,a,g3,d,e],[5,12297829382473038779,c,a,f,d,e],[5,12297829382473362095,c,a,f,d,e],[5,12297829382473362095,c,a,g,d,e],[5,12297829382489877419,c,a,f,d,e],[5,12297829382557248170,c,a,f,d,e],[5,12297829383618341546,c,a,f,d,e],[5,12297829403947870895,c,a,f,d,e],[5,12297829403947870895,c,a,g,d,e],[5,12298110861744777899,c,a,f,d,e],[5,12298110861744777899,c,a,g,d,e],[5,12298955299560008366,c,a,f,d,e],[5,12298955299560008366,c,a,g,d,e],[5,12299236757356915370,c,a,f,d,e],[5,12299236757356915370,c,a,g,d,e],[5,12299236778831424170,c,a,f,d,e],[5,12299236778831424170,c,a,g,d,e],[5,e1,h,a,f,d,e],[5,e1,h,a,g,d,e],[5,e1,c,a,f,j,e],[5,e1,c,a,f,k,d],[5,e1,c,a,f,d,e],[5,e1,c,a,f,d,c8],[5,e1,c,a,f,c9,e],[5,e1,c,a,j,g,e],[5,e1,c,a,k,g,d],[5,e1,c,a,g,d,e],[5,e1,c,a,g,d,c8],[5,e1,c,a,g,c9,e],[5,e1,c,b9,g,d,e],[5,e1,d5,a,f,d,e],[5,e1,d5,a,g,d,e],[5,12316969680893815466,c,a,f,d,e],[5,12316969972947135146,c,a,f,d,e],[5,12321755120571230975,c,a,a6,d,e],[5,12587185658598959786,c,a,f,d,e],[5,h,17215760176706661034,a,f,d,e],[5,h,17215760176706661034,a,g,d,e],[5,h,o,a,f,d,e],[5,h,o,a,g,d,e],[5,A,c,g0,a,d,e],[5,A,c,o,a,f,y],[5,f3,16927600444109941482,a,f,d,e],[5,f3,w,a,M,d,e],[5,14757390843741259976,o,a,f,d,e],[5,P,o,a,f,d,q],[5,g4,o,a,f,d,e],[5,c,16203951463051821056,o,a,f,e],[5,c,16204128072107073696,d7,a,d,e],[5,c,D,i8,f,d,e],[5,c,D,f7,f,d,e],[5,c,D,a2,d,p,e],[5,c,D,E,o,f,e],[5,c,D,o,f,d,e],[5,c,D,F,f,d,p],[5,c,16909515401974164138,a,f,d,e]]
def K_43 : List ℕ := [5,c,16909585769644599978,a,f,d,e]
def S_43 : List (List ℕ) := [[5,c,16927529799409904298,a,f,d,e],[5,c,i8,E,a,f,e],[5,c,i8,a,f,d,e],[5,c,i8,a,f,d,18446744072648392704],[5,c,i8,a,f,d,U],[5,c,i8,a,f,d,y],[5,c,i8,a,18429010054955990784,d,e],[5,c,i8,a,a7,d,e],[5,c,i8,a,a5,d,e],[5,c,i8,a,g,d,e],[5,c,16927600440168677376,f7,a,f,d],[5,c,f7,F,a,f,d],[5,c,f7,a,W,f,d],[5,c,f7,a,f,d,e],[5,c,f7,a,f,d,18446744072648442048],[5,c,f7,a,f,d,q],[5,c,f7,a,f,h6,e],[5,c,f7,a,f,x,e],[5,c,f7,a,18429010879577128704,d,e],[5,c,f7,a,a7,d,e],[5,c,f7,a,a4,d,e],[5,c,f7,a,g,d,e],[5,c,16927600444109925034,a,f,d,e],[5,c,16927600444109941482,a,f,d,Y],[5,c,16927600444109941482,a,f,Z,e],[5,c,17072020291429597184,o,a,f,e],[5,c,d7,h0,a,d,e],[5,c,d7,E,o,a,e],[5,c,d7,o,C,a,e],[5,c,d7,o,a,d,e],[5,c,d7,o,a,d,U],[5,c,d7,o,a,T,e],[5,c,d7,o,a,e,l],[5,c,a2,h0,a,d,e],[5,c,a2,E,o,a,e],[5,c,a2,o,a,d,e],[5,c,17197745777052134058,a,f,d,e],[5,c,h0,E,a,f,e],[5,c,h0,C,a,f,e],[5,c,h0,a,M,d,e],[5,c,h0,a,f,d,e],[5,c,h0,a,f,d,18446744072837136384],[5,c,h0,a,f,d,U],[5,c,h0,a,f,e,l],[5,c,h0,a,g,d,e],[5,c,h0,c3,f,d,e],[5,c,g0,o,a,d,e],[5,c,g0,a,f,d,e],[5,c,g0,a,g,d,e],[5,c,g0,a,d,e],[5,c,h3,a,d,p,e],[5,c,17215760176706661034,a,f,j,e],[5,c,17215760176706661034,a,f,d,e],[5,c,17215760176706661034,a,j,g,e],[5,c,17215760176706661034,a,g,d,e],[5,c,17216323083710540448,a,f,d,e],[5,c,17216323083710540448,a,g,d,e],[5,c,E,17216886075468458666,a,f,e],[5,c,E,o,F,a,f],[5,c,E,o,a,f,e],[5,c,E,o,a,f,U],[5,c,E,o,a,g,e],[5,c,E,F,a,f,p],[5,c,17216848547189524616,o,a,f,e]]
def K_44 : List ℕ := [5,c,17216886072605147136,o,a,f,l]
def S_44 : List (List ℕ) := [[5,c,17216886075468458666,F,a,f,d],[5,c,17216886075468458666,a,f,d,e],[5,c,17216886075468458666,a,f,d,U],[5,c,17216886075468458666,a,g,d,e],[5,c,17216886076546394794,a,f,d,e],[5,c,17216886076609309354,a,f,d,e],[5,c,17216886076613722112,o,a,f,e],[5,c,o,17216923606038006988,a,f,e],[5,c,o,F,a,f,d],[5,c,o,C,a,f,e],[5,c,o,C,a,f,U],[5,c,o,C,a,f,y],[5,c,o,C,a,a5,e],[5,c,o,C,a,g,e],[5,c,o,b8,a,f,e],[5,c,o,17361641480868896928,f,d,e],[5,c,o,b5,a,f,e],[5,c,o,a,18084767257870336000,f,e],[5,c,o,a,W,f,d],[5,c,o,a,X,f,e],[5,c,o,a,18229670572478745804,f,e],[5,c,o,a,18302903767802116608,d,e],[5,c,o,a,18370458793020553968,d,e],[5,c,o,a,18374123533996261376,f,e],[5,c,o,a,18374399481366970368,f,d],[5,c,o,a,M,d,e],[5,c,o,a,H,f,l],[5,c,o,a,N,d,e],[5,c,o,a,18374966859129727488,d,e],[5,c,o,a,f,18422537230001766400,e],[5,c,o,a,f,18441677528422547456,e],[5,c,o,a,f,j,e],[5,c,o,a,f,k,d],[5,c,o,a,f,18446462601596108800,e],[5,c,o,a,f,i4,e],[5,c,o,a,f,18446462602775101440,e],[5,c,o,a,f,d,e],[5,c,o,a,f,d,18446744071705198592],[5,c,o,a,f,d,Y],[5,c,o,a,f,d,18446744072648392704],[5,c,o,a,f,d,18446744072837136384],[5,c,o,a,f,d,U],[5,c,o,a,f,d,18446744072850540680],[5,c,o,a,f,d,y],[5,c,o,a,f,18446479160126672655,e],[5,c,o,a,f,18446556426588345685,e],[5,c,o,a,f,Z,e],[5,c,o,a,f,V,e],[5,c,o,a,f,18446674533894045888,e],[5,c,o,a,f,18446686903399861248,e],[5,c,o,a,f,18446687779573137408,e],[5,c,o,a,f,T,e],[5,c,o,a,f,T,U],[5,c,o,a,f,x,e],[5,c,o,a,f,18446742978492825600,e],[5,c,o,a,f,e,18446744072277852160],[5,c,o,a,f,e,18446744073423159296],[5,c,o,a,f,e,y],[5,c,o,a,f,e,l],[5,c,o,a,f,e,18446744073709538508],[5,c,o,a,f,U,l],[5,c,o,a,f,q,l],[5,c,o,a,f,y],[5,c,o,a,f,Q,l]]
def K_45 : List ℕ := [5,c,o,a,18379752299092377429,d,e]
def S_45 : List (List ℕ) := [[5,c,o,a,a6,d,e],[5,c,o,a,18429010054955990784,d,e],[5,c,o,a,a7,d,e],[5,c,o,a,18438017941407596448,d,e],[5,c,o,a,j,g,e],[5,c,o,a,a5,d,e],[5,c,o,a,k,g,d],[5,c,o,a,a4,d,e],[5,c,o,a,g,d,e],[5,c,o,a,g,d,U],[5,c,o,a,g,T,e],[5,c,o,a,g,e,l],[5,c,o,c3,f,d,e],[5,c,o,e7,g,d,e],[5,c,17216956719090543274,a,f,d,e],[5,c,17216956720235850410,a,f,d,e],[5,c,17216956720235850410,a,f,x,e],[5,c,17216961134316923562,a,M,d,e],[5,c,17216961135462187008,a,f,p,e],[5,c,17216961135462239436,a,f,p,e],[5,c,w,a,f,18446650250148939912,e],[5,c,w,a,f,p,y],[5,c,w,a,g2,d,e],[5,o,n,a,f,d,e],[5,w,a,18085043208171727530,f,d,q],[5,w,a,18229670572478745804,f,p,e],[5,w,a,f,d,18446650249289959560,e],[5,w,a,f,d,p,18446744072850540680],[5,w,a,f,18446650250148939912,e,q],[5,w,a,f,p,q,l],[6,0,b0,b,c,a,d,e],[6,0,b,c,a,f,d,e],[6,0,b,c,a,g,d,e],[6,255,b,c,a,f,d,e],[6,3855,b,c,a,f,d,e],[6,13107,b,c,a,f,d,e],[6,21845,b,c,a,f,d,e],[6,43690,b,c,a,f,d,e],[6,52428,b,c,a,f,d,e],[6,61680,b,c,a,f,d,e],[6,65280,b,c,a,f,d,e],[6,65535,b,c,a,f,d,e],[6,65535,b,c,a,g,d,e],[6,983055,b,c,a,f,d,e],[6,983055,b,c,a,g,d,e],[6,3342387,b,c,a,f,d,e],[6,5570645,b,c,a,f,d,e],[6,11141290,b,c,a,f,d,e],[6,13369548,b,c,a,f,d,e],[6,15728880,b,c,a,f,d,e],[6,16711680,b,c,a,f,d,e],[6,16711935,b,c,a,f,d,e],[6,16711935,b,c,a,g,d,e],[6,16777215,b,c,a,f,d,e],[6,50529027,b,c,a,f,d,e],[6,84215045,b,c,a,f,d,e]]
def K_46 : List ℕ := [6,168430090,b,c,a,f,d,e]
def S_46 : List (List ℕ) := [[6,202116108,b,c,a,f,d,e],[6,251662080,b,c,a,f,d,e],[6,252641280,b,c,a,f,d,e],[6,252645135,b,c,a,f,d,e],[6,252645135,b,c,a,g,d,e],[6,252706815,b,c,a,f,d],[6,252706815,b,c,a,f,d,e],[6,252706815,b,c,a,f,d,y],[6,268374015,b,c,a,f,d,e],[6,286331153,b,c,a,f,d,e],[6,572662306,b,c,a,f,d,e],[6,808464432,b,c,a,f,d,e],[6,855651072,b,c,a,f,d,e],[6,858980352,b,c,a,f,d,e],[6,858993459,b,c,a,N,d,e],[6,858993459,b,c,a,f,d,e],[6,858993459,b,c,a,18374966859418304307,d,e],[6,858993459,b,c,a,g,d,e],[6,859045887,b,c,a,f,d],[6,859045887,b,c,a,f,d,e],[6,859045887,b,c,a,f,d,U],[6,872363007,b,c,a,f,d,e],[6,1061109567,b,c,a,f,d,e],[6,1145324612,b,c,a,f,d,e],[6,1347440720,b,c,a,f,d,e],[6,1426085120,b,c,a,f,d,e],[6,1431633920,b,c,a,f,d,e],[6,1431655765,b,c,a,f,d,e],[6,1431655765,b,c,a,g,d,e],[6,1431699455,b,c,a,f,d,e],[6,1442797055,b,c,a,f,d,e],[6,1600085855,b,c,a,f,d,e],[6,2004318071,b,c,a,f,d],[6,2004318071,b,c,a,f,d,e],[6,2004318071,b,c,a,f,d,Y],[6,2290649224,b,c,a,f,d,e],[6,2694881440,b,c,a,f,d,e],[6,2852170240,b,c,a,f,d,e],[6,2863267840,b,c,a,f,d,e],[6,2863311530,z,c,a,f,d,e],[6,2863311530,b,c,a,f,d,e],[6,2863311530,b,c,a,g,d,e],[6,2863311530,12297829383904690175,c,a,f,d,e]]
def K_47 : List ℕ := [6,3233857728,b,c,a,f,d,e]
def S_47 : List (List ℕ) := [[6,3422604288,b,c,a,f,d,e],[6,3435921408,b,c,a,f,d,e],[6,3435973836,b,P,a,f,d,e],[6,3435973836,b,c,a,f,d,e],[6,3435973836,b,c,a,g,d,e],[6,3435973836,b,14757395259826634751,a,f,d,e],[6,3435973836,b,w,a,f,d,e],[6,4008636142,b,c,a,f,d],[6,4008636142,b,c,a,f,d,e],[6,4026593280,b,c,a,f,d,e],[6,4042260480,b,c,a,f,d,e],[6,4042322160,b,c,B,f,d,e],[6,4042322160,b,c,a,f,d,e],[6,4042322160,b,c,a,18374966859430690800,d,e],[6,4042322160,b,c,a,g,d,e],[6,4042322160,b,c,17361641481391046655,f,d,e],[6,4210752250,b,c,a,f,d],[6,4210752250,b,c,a,f,d,e],[6,4244438268,b,c,a,f,d,e],[6,4278190080,b,c,a,f,d,e],[6,4278255360,b,c,a,H,d,e],[6,4278255360,b,c,a,f,d,e],[6,4278255360,b,c,a,18374966859431673855,d,e],[6,4278255360,b,c,a,g,d,e],[6,4289396650,b,c,a,f,d,e],[6,4291624908,b,c,a,f,d,e],[6,4293984240,b,c,a,f,d],[6,4293984240,b,c,a,f,d,e],[6,4293984240,b,c,a,g,d],[6,4293984240,b,c,a,g,d,e],[6,4294901760,b,A,c,a,f,e],[6,4294901760,b,c,a,G,f,e],[6,4294901760,b,c,a,f,b1,e],[6,4294901760,b,c,a,f,d,e],[6,4294901760,b,c,a,f,18446462603027808255,e],[6,4294901760,b,c,a,f,p,e],[6,4294901760,b,c,a,f,R,e],[6,4294901760,b,c,a,g,d,e],[6,4294945450,b,c,a,f,d,e],[6,4294954188,b,c,a,f,d,e],[6,4294963440,b,c,a,f,d,e],[6,4294967040,b,c,a,f,d,e]]
def K_48 : List ℕ := [6,t,u,v,b,c,a]
def S_48 : List (List ℕ) := [[6,t,u,m,b,c,f],[6,t,u,r,b,a,f],[6,t,u,s,c,a,f],[6,t,u,b,c,a,f],[6,t,u,b,c,a,g],[6,t,b6,b,c,a,d],[6,t,v,m,b,c,d],[6,t,v,r,b,a,d],[6,t,v,s,c,a,d],[6,t,v,b,c,a,d],[6,t,b0,m,b,c,d],[6,t,b0,b,c,a,d],[6,t,b0,b,c,a,d,e],[6,t,m,r,b,f,d],[6,t,m,s,c,f,d],[6,t,m,b,c,f,d],[6,t,m,b,c,g,d],[6,t,r,s,a,f,d],[6,t,r,b,a,f,d],[6,t,r,b,a,g,d],[6,t,s,c,a,f,d]]
def K_49 : List ℕ := [6,t,s,c,a,g,d]
def S_49 : List (List ℕ) := [[6,t,i,c,a,f,d],[6,t,i,c,a,f,d,e],[6,t,i,c,a,g,d],[6,t,i,c,a,g,d,e],[6,t,z,c,a,f,d,S],[6,t,b,h,a,f,d],[6,t,b,h,a,f,d,e],[6,t,b,h,a,g,d],[6,t,b,h,a,g,d,e],[6,t,b,14757170083281174528,c,a,f],[6,t,b,14757170083281174528,c,a,f,e],[6,t,b,P,a,f,d,q],[6,t,b,c,D,f,d],[6,t,b,c,D,f,d,e],[6,t,b,c,a2,a,d],[6,t,b,c,a2,a,d,e],[6,t,b,c,E,a,f],[6,t,b,c,E,a,f,e],[6,t,b,c,F,a,f,d],[6,t,b,c,a,b9,d],[6,t,b,c,a,W,f,d],[6,t,b,c,a,X,f],[6,t,b,c,a,X,f,e],[6,t,b,c,a,18374686483966525440,f],[6,t,b,c,a,18374686483966525440,f,e],[6,t,b,c,a,M,d],[6,t,b,c,a,M,d,e],[6,t,b,c,a,N,d],[6,t,b,c,a,N,d,e]]
def K_50 : List ℕ := [6,t,b,c,a,f,j]
def S_50 : List (List ℕ) := [[6,t,b,c,a,f,j,e],[6,t,b,c,a,f,k,d],[6,t,b,c,a,f,d],[6,t,b,c,a,f,d,e],[6,t,b,c,a,f,d,Y],[6,t,b,c,a,f,d,U],[6,t,b,c,a,f,d,y],[6,t,b,c,a,f,Z],[6,t,b,c,a,f,Z,e],[6,t,b,c,a,f,V],[6,t,b,c,a,f,V,e],[6,t,b,c,a,f,x],[6,t,b,c,a,f,x,e],[6,t,b,c,a,18374966859430690800,d],[6,t,b,c,a,18374966859430690800,d,e],[6,t,b,c,a,a6,d],[6,t,b,c,a,a6,d,e],[6,t,b,c,a,a7,d],[6,t,b,c,a,a7,d,e],[6,t,b,c,a,j,g],[6,t,b,c,a,j,g,e],[6,t,b,c,a,a5,d],[6,t,b,c,a,a5,d,e],[6,t,b,c,a,k,g,d],[6,t,b,c,a,a4,d],[6,t,b,c,a,a4,d,e],[6,t,b,c,a,g,d],[6,t,b,c,a,g,d,e],[6,t,b,n,a,f,d],[6,t,b,n,a,f,d,e],[6,t,c,o,a,f,d]]
def K_51 : List ℕ := [6,t,c,o,a,f,d,e]
def S_51 : List (List ℕ) := [[6,64424509455,b,c,a,f,d,e],[6,64424509455,b,c,a,g,d,e],[6,219043332147,b,c,a,f,d,e],[6,365072220245,b,c,a,f,d,e],[6,730144440490,b,c,a,f,d,e],[6,876173328588,b,c,a,f,d,e],[6,1030792151280,b,c,a,f,d,e],[6,1095216660480,b,c,a,f,d,e],[6,1095216660735,b,c,a,f,d,e],[6,1095216660735,b,c,a,g,d,e],[6,1095216726015,b,c,a,f,d,e],[6,1095233372415,b,c,a,f,d,e],[6,1099511627775,b,c,a,f,d,e],[6,3311419785987,b,c,a,f,d,e],[6,5519032976645,b,c,a,f,d,e],[6,11038065953290,b,c,a,f,d,e],[6,13245679143948,b,c,a,f,d,e],[6,16492674420480,b,c,a,f,d,e],[6,16557098926080,b,c,a,f,d,e],[6,16557098929935,b,c,a,f,d,e],[6,16557098929935,b,c,a,g,d,e],[6,16557098991615,b,c,a,f,d,e],[6,16557098991615,b,c,a,f,x,e],[6,16557098991615,b,c,a,f,e],[6,16557351571215,b,c,a,f,d,e],[6,16561393893375,b,c,a,f,d,e],[6,17587891081215,b,c,a,f,d,e],[6,18764712120593,b,c,a,f,d,e],[6,37529424241186,b,c,a,f,d,e],[6,52982716575792,b,c,a,f,d,e],[6,56075093029632,b,c,a,f,d,e],[6,56294136348672,b,c,a,f,d,e],[6,56294136361779,b,c,a,f,d,e],[6,56294136361779,b,c,a,g,d,e],[6,56294136414207,b,c,a,f,d,e],[6,56294995342131,b,c,a,f,d,e],[6,56298431315967,b,c,a,f,d,e],[6,57170309690367,b,c,a,f,d,e],[6,69539815505727,b,c,a,f,d,e],[6,75058848482372,b,c,a,f,d,e],[6,88304527626320,b,c,a,f,d,e],[6,93458488382720,b,c,a,f,d,e],[6,93823560581120,b,c,a,f,d,e],[6,93823560602965,b,c,a,M,d,e],[6,93823560602965,b,c,a,f,d,e],[6,93823560602965,b,c,a,18374967224487182165,d,e]]
def K_52 : List ℕ := [6,93823560602965,b,c,a,g,d,e]
def S_52 : List (List ℕ) := [[6,93823560646655,b,c,a,f,d,e],[6,93823560646655,b,c,a,f,V,e],[6,93823560646655,b,c,a,f,e],[6,93824992236885,b,c,a,f,d,e],[6,93827855548415,b,c,a,f,d,e],[6,94553705043455,b,c,a,f,d,e],[6,104861626556255,b,c,a,f,d,e],[6,131352984844151,b,c,a,f,d,e],[6,131352984844151,b,c,a,f,Z,e],[6,131352984844151,b,c,a,f,e],[6,150117696964744,b,c,a,f,d,e],[6,176609055252640,b,c,a,f,d,e],[6,186916976765440,b,c,a,f,d,e],[6,187647121162240,b,c,a,f,d,e],[6,187647121205930,O,c,a,f,d,e],[6,187647121205930,b,c,a,f,d,e],[6,187647121205930,b,c,a,g,d,e],[6,187647121205930,12297923206033637375,c,a,f,d,e],[6,187647121205930,c,w,a,f,d,e],[6,187649984473770,b,c,a,f,d,e],[6,211930866303168,b,c,a,f,d,e],[6,224300372118528,b,c,a,f,d,e],[6,225176545394688,b,c,a,f,d,e],[6,225176545447116,b,A,a,f,d,e],[6,225176545447116,b,c,a,f,d,e],[6,225176545447116,b,c,a,g,d,e],[6,225176545447116,b,14757451553104003071,a,f,d,e],[6,225179981368524,b,c,a,f,d,e],[6,262705969688302,b,c,a,f,d,e],[6,262705969688302,b,c,a,f,e],[6,263882790727680,b,c,a,f,d,e],[6,264913582817280,b,c,a,f,d,e],[6,264913582878960,b,c,C,f,d,e],[6,264913582878960,b,c,a,f,d,e],[6,264913582878960,b,c,a,18374967890207113200,d,e],[6,264913582878960,b,c,a,g,d,e],[6,264913582878960,b,c,17361658038237331455,f,d,e],[6,264917625139440,b,c,a,f,d,e],[6,275951648832250,b,c,a,f,d,e],[6,278159262022908,b,c,a,f,d,e],[6,278159262022908,b,c,a,f,e],[6,280375465082880,b,c,a,f,d,e]]
def K_53 : List ℕ := [6,280375465148160,b,c,a,G,d,e]
def S_53 : List (List ℕ) := [[6,280375465148160,b,c,a,f,d,e],[6,280375465148160,b,c,a,18374967954631622655,d,e],[6,280375465148160,b,c,a,g,d,e],[6,280379743338240,b,c,a,f,d,e],[6,281105609588650,b,c,a,f,d,e],[6,281251638476748,b,c,a,f,d,e],[6,281406257299440,b,c,a,f,d,e],[6,281406257299440,b,c,a,f,e],[6,281406257299440,b,c,a,g,d,e],[6,281406257299440,b,c,a,g,e],[6,281470681743360,z,b,c,a,f,d],[6,281470681743360,b,c,a,H,f,d],[6,281470681743360,b,c,a,f,b1,d],[6,281470681743360,b,c,a,f,d,e],[6,281470681743360,b,c,a,f,d,18446744069414649855],[6,281470681743360,b,c,a,f,d,q],[6,281470681743360,b,c,a,f,d,Q],[6,281470681743360,b,c,a,g,d,e],[6,281470681787050,b,c,a,f,d,e],[6,281470681795788,b,c,a,f,d,e],[6,281470681805040,b,c,a,f,d,e],[6,281470681808640,b,c,a,f,d,e],[6,u,b6,b,c,a,e],[6,u,v,m,b,c,e],[6,u,v,r,b,a,e],[6,u,v,s,c,a,e],[6,u,v,b,c,a,e],[6,u,b0,m,b,c,e],[6,u,b0,b,c,a,d,e],[6,u,b0,b,c,a,e],[6,u,m,r,b,f,e],[6,u,m,s,c,f,e]]
def K_54 : List ℕ := [6,u,m,b,c,f,e]
def S_54 : List (List ℕ) := [[6,u,m,b,c,g,e],[6,u,r,s,a,f,e],[6,u,r,b,a,f,e],[6,u,r,b,a,g,e],[6,u,s,c,a,f,e],[6,u,s,c,a,g,e],[6,u,i,c,a,f,d,e],[6,u,i,c,a,f,e],[6,u,i,c,a,g,d,e],[6,u,i,c,a,g,e],[6,u,O,c,a,f,p,e],[6,u,b,12297923203170304000,c,a,f],[6,u,b,12297923203170304000,c,a,f,d],[6,u,b,h,a,f,d,e],[6,u,b,h,a,f,e],[6,u,b,h,a,g,d,e],[6,u,b,h,a,g,e],[6,u,b,A,a,f,T,e],[6,u,b,c,D,f,d,e],[6,u,b,c,D,f,e],[6,u,b,c,a2,a,d,e],[6,u,b,c,a2,a,e],[6,u,b,c,E,a,f,e],[6,u,b,c,F,a,f],[6,u,b,c,F,a,f,d],[6,u,b,c,a,b9,e],[6,u,b,c,a,W,f]]
def K_55 : List ℕ := [6,u,b,c,a,W,f,d]
def S_55 : List (List ℕ) := [[6,u,b,c,a,X,f,e],[6,u,b,c,a,M,d,e],[6,u,b,c,a,M,e],[6,u,b,c,a,N,d,e],[6,u,b,c,a,N,e],[6,u,b,c,a,f,18374967950353367040],[6,u,b,c,a,f,18374967950353367040,d],[6,u,b,c,a,f,j,e],[6,u,b,c,a,f,k],[6,u,b,c,a,f,k,d],[6,u,b,c,a,f,d,e],[6,u,b,c,a,f,d,Y],[6,u,b,c,a,f,d,U],[6,u,b,c,a,f,d,y],[6,u,b,c,a,f,Z,e],[6,u,b,c,a,f,V,e],[6,u,b,c,a,f,x,e],[6,u,b,c,a,f,e],[6,u,b,c,a,f,Y],[6,u,b,c,a,f,U],[6,u,b,c,a,f,y],[6,u,b,c,a,18374967890207113200,d,e],[6,u,b,c,a,18374967890207113200,e],[6,u,b,c,a,a6,d,e],[6,u,b,c,a,a6,e],[6,u,b,c,a,a7,d,e],[6,u,b,c,a,a7,e],[6,u,b,c,a,j,g,e],[6,u,b,c,a,a5,d,e],[6,u,b,c,a,a5,e],[6,u,b,c,a,k,g]]
def K_56 : List ℕ := [6,u,b,c,a,k,g,d]
def S_56 : List (List ℕ) := [[6,u,b,c,a,a4,d,e],[6,u,b,c,a,a4,e],[6,u,b,c,a,g,d,e],[6,u,b,c,a,g,e],[6,u,b,n,a,f,d,e],[6,u,b,n,a,f,e],[6,u,c,o,a,f,d,e],[6,u,c,o,a,f,e],[6,281470698520575,b,c,a,f,d,e],[6,281470934450175,b,c,a,f,d,e],[6,281471540789247,b,c,a,f,d,e],[6,281472113442815,b,c,a,f,d,e],[6,281474976710655,b,c,a,f,d,e],[6,281474976710655,b,c,a,g,d,e],[6,844437815230467,b,c,a,f,d,e],[6,844437815230467,b,c,a,g,d,e],[6,1407396358717445,b,c,a,f,d,e],[6,1407396358717445,b,c,a,g,d,e],[6,2814792717434890,b,c,a,f,d,e],[6,2814792717434890,b,c,a,g,d,e],[6,3377751260921868,b,c,a,f,d,e],[6,3377751260921868,b,c,a,g,d,e],[6,4222124651642880,b,c,a,f,d,e],[6,4222124651642880,b,c,a,g,d,e],[6,4222189075169280,b,c,a,f,d,e],[6,4222189075169280,b,c,a,g,d,e],[6,b6,m,b,c,d,e],[6,b6,r,b,a,d,e],[6,b6,s,c,a,d,e],[6,b6,i,c,a,f,d,e],[6,b6,i,c,a,g,d,e],[6,b6,i,c,a,d,e],[6,b6,b,h,a,f,d,e],[6,b6,b,h,a,g,d,e],[6,b6,b,h,a,d,e]]
def K_57 : List ℕ := [6,b6,b,c,a,f,j,e]
def S_57 : List (List ℕ) := [[6,b6,b,c,a,f,k,d],[6,b6,b,c,a,f,d,e],[6,b6,b,c,a,f,d,c8],[6,b6,b,c,a,f,c9,e],[6,b6,b,c,a,j,g,e],[6,b6,b,c,a,j,e],[6,b6,b,c,a,k,g,d],[6,b6,b,c,a,k,d],[6,b6,b,c,a,g,d,e],[6,b6,b,c,a,g,d,c8],[6,b6,b,c,a,g,c9,e],[6,b6,b,c,a,d,e],[6,b6,b,c,a,d,c8],[6,b6,b,c,a,c9,e],[6,b6,b,c,b9,g,d,e],[6,b6,b,c,b9,d,e],[6,b6,b,d5,a,f,d,e],[6,b6,b,d5,a,g,d,e],[6,b6,b,d5,a,d,e],[6,b6,e1,c,a,f,d,e],[6,b6,e1,c,a,g,d,e],[6,b6,e1,c,a,d,e],[6,4222189091881215,b,c,a,f,d,e],[6,4222189091881215,b,c,a,a4,d,e],[6,4222189091881215,b,c,a,d,e],[6,4222189327814415,b,c,a,f,d,e],[6,4222193370136575,b,c,a,f,k,d],[6,4222193370136575,b,c,a,f,d],[6,4222193370136575,b,c,a,f,d,e],[6,4222193370136575,b,c,a,k,g,d],[6,4222193370136575,b,c,a,g,d],[6,4222193370136575,b,c,a,g,d,e]]
def K_58 : List ℕ := [6,4223219868303615,b,c,a,f,d,e]
def S_58 : List (List ℕ) := [[6,4223219868303615,b,c,a,a5,d,e],[6,4223219868303615,b,c,a,d,e],[6,4238681750572815,b,c,a,f,d,e],[6,4503595333451775,b,c,a,f,j,e],[6,4503595333451775,b,c,a,f,d,e],[6,4503595333451775,b,c,a,f,e],[6,4503595333451775,b,c,a,j,g,e],[6,4503595333451775,b,c,a,g,d,e],[6,4503595333451775,b,c,a,g,e],[6,4785147619639313,b,c,a,f,d,e],[6,9570295239278626,b,c,a,f,d,e],[6,13511005043687472,b,c,a,f,d,e],[6,14355223815585792,b,c,a,f,d,e],[6,14355442855575552,b,c,a,f,d,e],[6,14355442858917939,b,c,a,f,d,e],[6,14355442858917939,b,c,a,g,d,e],[6,14355442872287487,b,c,a,f,d,e],[6,14355443714569011,b,c,a,f,d,e],[6,14355447150542847,b,c,a,f,d,e],[6,14356319032246527,b,c,a,f,d,e],[6,14411517951947571,b,c,a,f,d,e],[6,14636694497394687,b,c,a,f,d,e],[6,17733194119839807,b,c,a,f,d,e],[6,17733194119839807,b,c,a,a7,d,e],[6,17733194119839807,b,c,a,d,e],[6,19140590478557252,b,c,a,f,d,e],[6,22518341739479120,b,c,a,f,d,e],[6,23925373025976320,b,c,a,f,d,e],[6,23925738092625920,b,c,a,f,d,e],[6,23925738098196565,b,c,a,f,d,e],[6,23925738098196565,b,c,a,g,d,e],[6,23925738109337855,b,c,a,f,d,e],[6,23925739524281685,b,c,a,f,d,e],[6,23925742387593215,b,c,a,f,d,e],[6,23926468242637055,b,c,a,f,d,e],[6,24019196586579285,b,c,a,f,d,e],[6,24206843707785215,b,c,a,f,d,e],[6,26740530815631455,b,c,a,f,d,e],[6,26740530815631455,b,c,a,a6,d,e],[6,26740530815631455,b,c,a,d,e],[6,33496033337475191,b,c,a,f,d,e]]
def K_59 : List ℕ := [6,38281180957114504,b,c,a,f,d,e]
def S_59 : List (List ℕ) := [[6,45036683478958240,b,c,a,f,d,e],[6,47850746051952640,b,c,a,f,d,e],[6,47851476185251840,b,c,a,f,d,e],[6,47851476196393130,I,c,a,f,d,e],[6,47851476196393130,b,c,a,f,d,e],[6,47851476196393130,b,c,a,g,d,e],[6,47851476196393130,12321755120571230975,c,a,f,d,e],[6,47851479048563370,b,c,a,f,d,e],[6,48038393173158570,b,c,a,f,d,e],[6,54044020174749888,b,c,a,f,d,e],[6,57420895262343168,b,c,a,f,d,e],[6,57421771422302208,b,c,a,f,d,e],[6,57421771435671756,b,J,a,f,d,e],[6,57421771435671756,b,c,a,f,d,e],[6,57421771435671756,b,c,a,g,d,e],[6,57421771435671756,b,14771750701826559231,a,f,d,e],[6,57421774858276044,b,c,a,f,d,e],[6,57646071807790284,b,c,a,f,d,e],[6,66992066674950382,b,c,a,f,d,e],[6,66992066674950382,b,c,a,d,e],[6,67553994426286080,b,c,a,f,d,e],[6,67555025202708480,b,c,a,f,d,e],[6,67555025218437360,b,c,b4,f,d,e],[6,67555025218437360,b,c,a,f,d,e],[6,67555025218437360,b,c,a,g,d,e],[6,67555025218437360,b,c,b9,f,d,e],[6,67555029245030640,b,c,a,f,d,e],[6,67818908009165040,b,c,a,f,d,e],[6,70369817935872250,b,c,a,f,d,e],[6,70932776479359228,b,c,a,f,d,e],[6,71776119061217280,b,c,a,f,d,e],[6,71776119077928960,b,c,a,G,f,e],[6,71776119077928960,b,c,a,f,d,e],[6,71776119077928960,b,c,a,f,d,18446744069431296000],[6,71776119077928960,b,c,a,f,18446463698244403455,e],[6,71776119077928960,b,c,a,g,d,e],[6,71776123356119040,b,c,a,f,d,e],[6,71776849222369450,b,c,a,f,d,e],[6,71776849222369450,b,c,a,d,e],[6,71776995251257548,b,c,a,f,d,e],[6,71777149870080240,b,c,a,f,d,e],[6,71777214277877760,b,c,a,H,f,d],[6,71777214277877760,b,c,a,f,d,e],[6,71777214277877760,b,c,a,f,d,18446744069431296255],[6,71777214277877760,b,c,a,f,18446463698244403200,e]]
def K_60 : List ℕ := [6,71777214277877760,b,c,a,g,d,e]
def S_60 : List (List ℕ) := [[6,71777214289019050,b,c,a,f,d,e],[6,71777214291247308,b,c,a,f,d,e],[6,71777214291247308,b,c,a,d,e],[6,71777214293606640,b,c,a,f,d,e],[6,71777214294589440,b,c,a,f,d,e],[6,v,b0,b,c,a,d,e],[6,v,m,r,b,d,e],[6,v,m,s,c,d,e],[6,v,m,b,c,d,e],[6,v,r,s,a,d,e],[6,v,r,b,a,d,e],[6,v,s,c,a,d,e],[6,v,i,c,a,f,d,e],[6,v,i,c,a,g,d,e],[6,v,i,c,a,d,e],[6,v,b,h,a,f,d,e],[6,v,b,h,a,g,d,e],[6,v,b,h,a,d,e],[6,v,b,c,D,f,d,e],[6,v,b,c,D,d,e],[6,v,b,c,a2,a,d,e],[6,v,b,c,E,a,f,e],[6,v,b,c,E,a,e],[6,v,b,c,F,a,f,d],[6,v,b,c,F,a,d],[6,v,b,c,b4,g,d,e],[6,v,b,c,a,W,f,d],[6,v,b,c,a,W,d],[6,v,b,c,a,X,f,e]]
def K_61 : List ℕ := [6,v,b,c,a,X,e]
def S_61 : List (List ℕ) := [[6,v,b,c,a,M,d,e],[6,v,b,c,a,N,d,e],[6,v,b,c,a,f,j,e],[6,v,b,c,a,f,k,d],[6,v,b,c,a,f,d,e],[6,v,b,c,a,f,d,18446744069431296000],[6,v,b,c,a,f,d,Y],[6,v,b,c,a,f,d,U],[6,v,b,c,a,f,d,y],[6,v,b,c,a,f,18446463698244403200,e],[6,v,b,c,a,f,Z,e],[6,v,b,c,a,f,V,e],[6,v,b,c,a,f,x,e],[6,v,b,c,a,a6,d,e],[6,v,b,c,a,a7,d,e],[6,v,b,c,a,j,g,e],[6,v,b,c,a,j,e],[6,v,b,c,a,a5,d,e],[6,v,b,c,a,k,g,d],[6,v,b,c,a,k,d],[6,v,b,c,a,a4,d,e],[6,v,b,c,a,g,d,e],[6,v,b,c,a,d,e],[6,v,b,c,a,d,18446744069431296000],[6,v,b,c,a,d,Y],[6,v,b,c,a,d,U],[6,v,b,c,a,d,y],[6,v,b,c,a,18446463698244403200,e],[6,v,b,c,a,Z,e],[6,v,b,c,a,V,e],[6,v,b,c,a,x,e],[6,v,b,c,b9,g,d,e]]
def K_62 : List ℕ := [6,v,b,n,a,f,d,e]
def S_62 : List (List ℕ) := [[6,v,b,n,a,d,e],[6,v,c,o,a,f,d,e],[6,v,c,o,a,d,e],[6,71777214294654975,b,c,a,f,d,e],[6,71777214546251775,b,c,a,f,d,e],[6,71777215150240767,b,c,a,N,d,e],[6,71777215150240767,b,c,a,f,d,e],[6,71777215150240767,b,c,a,d,e],[6,71777215720674815,b,c,a,f,d,e],[6,71777218572845055,b,c,a,f,d,e],[6,71777218572845055,b,c,a,g,d,e],[6,71793706969010175,b,c,a,f,d,e],[6,71833289387619327,b,c,a,f,d,e],[6,71870672782972415,b,c,a,M,d,e],[6,71870672782972415,b,c,a,f,d,e],[6,71870672782972415,b,c,a,d,e],[6,72057589742960640,b,c,a,f,d,e],[6,72057589759737855,b,c,a,f,d,e],[6,72057589759737855,b,c,a,g,d,e],[6,72057594037927935,b,c,a,f,d,e],[6,72340172838076673,b,c,a,f,d,e],[6,144680345676153346,b,c,a,f,d,e],[6,216176080698999552,b,c,a,f,d,e],[6,217017207094444032,b,c,a,f,d,e],[6,217020518463700992,b,c,a,f,d,e],[6,217020518514230019,b,c,a,X,f,e],[6,217020518514230019,b,c,a,f,d,e],[6,217020518514230019,b,c,a,f,18446465914447528707,e],[6,217020518514230019,b,c,a,g,d,e],[6,217020518716346127,b,c,a,f,d,e],[6,217020519322694451,b,c,a,f,d,e],[6,217020522758668287,b,c,a,f,d,e],[6,217033764193373967,b,c,a,f,d,e],[6,217073501230805811,b,c,a,f,d,e],[6,217298677776252927,b,c,a,X,f,e],[6,217298677776252927,b,c,a,f,d,e],[6,217298677776252927,b,c,a,f,e],[6,220398269775151887,b,c,a,f,d,e],[6,230531523557917491,b,c,a,f,d,e],[6,287953294993589247,b,c,a,f,d,e],[6,289360691352306692,b,c,a,f,d,e]]
def K_63 : List ℕ := [6,360293467831665920,b,c,a,f,d,e]
def S_63 : List (List ℕ) := [[6,361695345157406720,b,c,a,f,d,e],[6,361700864106168320,b,c,a,f,d,e],[6,361700864190383365,b,c,a,W,f,d],[6,361700864190383365,b,c,a,f,d,e],[6,361700864190383365,b,c,a,f,d,18446744069498799365],[6,361700864190383365,b,c,a,g,d,e],[6,361700864358813455,b,c,a,f,d,e],[6,361700865537824085,b,c,a,f,d,e],[6,361700868401135615,b,c,a,W,f,d],[6,361700868401135615,b,c,a,f,d],[6,361700868401135615,b,c,a,f,d,e],[6,361711902256336655,b,c,a,f,d,e],[6,361789168718009685,b,c,a,f,d,e],[6,361976815839215615,b,c,a,f,d,e],[6,364515656907818255,b,c,a,f,d,e],[6,384219205929862485,b,c,a,f,d,e],[6,432070682126255615,b,c,a,f,d,e],[6,506381209866536711,b,c,a,f,d,e],[6,578721382704613384,b,c,a,f,d,e],[6,720586935663331840,b0,b,c,a,d,e],[6,720586935663331840,b,c,a,f,d,e],[6,723390690314813440,b,c,a,f,d,e],[6,723401728212336640,b,c,a,f,d,e],[6,723401728380766730,b0,b,c,a,d,e],[6,723401728380766730,K,c,a,f,d,e],[6,723401728380766730,b,c,a,f,d,e],[6,723401728380766730,b,c,a,f,18446473641093696010,e],[6,723401728380766730,b,c,a,g,d,e],[6,723401728380766730,12659530246663417775,c,a,f,d,e],[6,723401731075648170,b,c,a,f,d,e],[6,723578337436019370,b,c,a,f,d,e],[6,768438411859724970,b,c,a,f,d,e],[6,864704322795998208,b0,b,c,a,d,e],[6,864704322795998208,b,c,a,f,d,e],[6,868068828377776128,b,c,a,f,d,e],[6,868082073854803968,b,c,a,f,d,e],[6,868082074056920076,b0,b,c,a,d,e],[6,868082074056920076,b,L,a,f,d,e],[6,868082074056920076,b,c,a,f,d,e],[6,868082074056920076,b,c,a,f,d,18446744069616700428],[6,868082074056920076,b,c,a,g,d,e],[6,868082074056920076,b,14974415777481871311,a,f,d,e],[6,868082077290777804,b,c,a,f,d,e],[6,868294004923223244,b,c,a,f,d,e],[6,922126094231669964,b,c,a,f,d,e],[6,1012762419733073422,b,c,a,f,d,e]]
def K_64 : List ℕ := [6,1012762419733073422,b,c,f,d,e]
def S_64 : List (List ℕ) := [[6,1080863910820577280,b0,b,c,a,d,e],[6,1080863910820577280,b,c,a,f,d,e],[6,1080880403243335680,b0,b,c,a,d,e],[6,1080880403243335680,b,c,a,f,d,e],[6,b0,b0,b,c,a,d,e],[6,b0,1085086035472220160,b,c,a,d,e],[6,b0,1085102592318504960,b,c,a,d,e],[6,b0,m,r,b,d,e],[6,b0,m,s,c,d,e],[6,b0,m,b,c,a,d,e],[6,b0,m,b,c,d,e],[6,b0,1152657617789587455,b,c,a,d,e],[6,b0,r,b,c,a,d,e],[6,b0,r,b,a,d,e],[6,b0,s,b,c,a,d,e],[6,b0,s,c,a,d,e],[6,b0,a3,b,c,a,d,e],[6,b0,K,b,c,a,d,e],[6,b0,I,b,c,a,d,e],[6,b0,O,b,c,a,d,e],[6,b0,z,b,c,a,d,e],[6,b0,b,b,c,a,d,e],[6,b0,b,12658122850304700330,c,a,d,e],[6,b0,b,12659530246663417775,c,a,d,e],[6,b0,b,L,c,a,d,e],[6,b0,b,J,c,a,d,e],[6,b0,b,A,c,a,d,e],[6,b0,b,P,c,a,d,e],[6,b0,b,c,c,a,d,e],[6,b0,b,c,14973571339666640844,a,d,e],[6,b0,b,c,14974415777481871311,a,d,e],[6,b0,b,c,w,a,d,e],[6,b0,b,c,b4,a,d,e],[6,b0,b,c,C,a,d,e],[6,b0,b,c,B,a,d,e],[6,b0,b,c,a,a,d,e],[6,b0,b,c,a,b9,d,e],[6,b0,b,c,a,a0,d,e],[6,b0,b,c,a,a1,d,e],[6,b0,b,c,a,G,d,e],[6,b0,b,c,a,H,d,e]]
def K_65 : List ℕ := [6,b0,b,c,a,f,d,e]
def S_65 : List (List ℕ) := [[6,b0,b,c,a,18379189048491114255,d,e],[6,b0,b,c,a,a8,d,e],[6,b0,b,c,a,a9,d,e],[6,b0,b,c,a,g,d,e],[6,b0,b,c,a,b1,d,e],[6,b0,b,c,a,d,d,e],[6,b0,b,c,a,d,18446479095702163200,e],[6,b0,b,c,a,d,18446479160126672655,e],[6,b0,b,c,a,d,p,e],[6,b0,b,c,a,d,T,e],[6,b0,b,c,a,d,R,e],[6,b0,b,c,a,d,b2,e],[6,b0,b,c,a,d,e],[6,b0,b,c,a,d,e,e],[6,b0,b,c,a,d,e,18446744069666246400],[6,b0,b,c,a,d,e,18446744069667229455],[6,b0,b,c,a,d,e,S],[6,b0,b,c,a,d,e,q],[6,b0,b,c,a,d,e,Q],[6,b0,b,c,a,d,e,b3],[6,b0,b,c,a,d,e,l],[6,b0,b,c,a,d,e,18446744073709551615],[6,b0,b,c,g,d,e],[6,1080880407521591040,1085102596613472255,b,c,a,d,e],[6,1080880407521591040,b,c,B,a,d,e],[6,1080880407521591040,b,c,a,f,d,e],[6,1080880407521591040,b,c,a,d,e],[6,1081144286285725440,1085367506154029055,b,c,a,d,e],[6,1081144286285725440,b,c,C,a,d,e],[6,1081144286285725440,b,c,a,f,d,e],[6,1081144286285725440,b,c,a,d,e],[6,1083695196212432650,b,c,a,f,d,e],[6,1084258154755919628,b,c,a,f,d,e],[6,1085086035219578880,b,c,a,f,d,e],[6,1085086035472220160,b,c,C,a,f,e],[6,1085086035472220160,b,c,a,f,d,e],[6,1085086035472220160,b,c,a,f,18446479160126672655,e],[6,1085086035472220160,b,c,a,f,e,l],[6,1085086035472220160,b,c,a,g,d,e],[6,1085086039514480640,1085102596613472255,b,c,a,f,e],[6,1085086039514480640,b,c,B,a,f,e],[6,1085086039514480640,b,c,a,f,d,e]]
def K_66 : List ℕ := [6,1085086039514480640,b,c,a,f,e]
def S_66 : List (List ℕ) := [[6,1085097073538173450,b,c,a,f,d,e],[6,1085099281151364108,b,c,a,f,d,e],[6,1085102528146640640,b,c,a,f,d,e],[6,1085102592318504960,b,c,B,a,f,d],[6,1085102592318504960,b,c,a,f,d,e],[6,1085102592318504960,b,c,a,f,d,18446744069667229455],[6,1085102592318504960,b,c,a,f,d,l],[6,1085102592318504960,b,c,a,g,d,e],[6,1085102592486935050,b,c,a,f,d,e],[6,1085102592520621068,b,c,a,f,d,e],[6,1085102592570167040,b,c,a,f,d,e],[6,1085102592571146240,b,c,a,f,d,e],[6,m,r,s,f,d,e],[6,m,r,b,f,d,e],[6,m,r,b,g,d,e],[6,m,s,c,f,d,e],[6,m,s,c,g,d,e],[6,m,i,c,a,f,d,e],[6,m,i,c,a,g,d,e],[6,m,i,c,f,d,e],[6,m,i,c,g,d,e],[6,m,b,12610271374108307200,c,a,d,e],[6,m,b,12610271374108307200,c,d,e],[6,m,b,h,a,f,d,e],[6,m,b,h,a,g,d,e],[6,m,b,h,f,d,e],[6,m,b,h,g,d,e],[6,m,b,c,14916149568230969088,a,d,e],[6,m,b,c,14916149568230969088,d,e],[6,m,b,c,D,f,d,e],[6,m,b,c,a2,a,d,e],[6,m,b,c,a2,d,e]]
def K_67 : List ℕ := [6,m,b,c,E,a,f,e]
def S_67 : List (List ℕ) := [[6,m,b,c,E,f,e],[6,m,b,c,F,a,f,d],[6,m,b,c,F,f,d],[6,m,b,c,a,W,f,d],[6,m,b,c,a,X,f,e],[6,m,b,c,a,18374702976624234240,d,e],[6,m,b,c,a,M,d,e],[6,m,b,c,a,18374966855388368640,d,e],[6,m,b,c,a,N,d,e],[6,m,b,c,a,f,j,e],[6,m,b,c,a,f,k,d],[6,m,b,c,a,f,d,e],[6,m,b,c,a,f,d,18446744069616700428],[6,m,b,c,a,f,d,Y],[6,m,b,c,a,f,d,U],[6,m,b,c,a,f,d,y],[6,m,b,c,a,f,18446473641093696010,e],[6,m,b,c,a,f,Z,e],[6,m,b,c,a,f,V,e],[6,m,b,c,a,f,x,e],[6,m,b,c,a,a6,d,e],[6,m,b,c,a,a7,d,e],[6,m,b,c,a,j,g,e],[6,m,b,c,a,a5,d,e],[6,m,b,c,a,k,g,d],[6,m,b,c,a,a4,d,e],[6,m,b,c,a,g,d,e],[6,m,b,c,b9,d,e],[6,m,b,c,W,f,d],[6,m,b,c,X,f,e],[6,m,b,c,18374702976624234240,d,e],[6,m,b,c,M,d,e],[6,m,b,c,18374966855388368640,d,e],[6,m,b,c,N,d,e],[6,m,b,c,f,j,e]]
def K_68 : List ℕ := [6,m,b,c,f,k,d]
def S_68 : List (List ℕ) := [[6,m,b,c,f,d,e],[6,m,b,c,f,d,18446744069616700428],[6,m,b,c,f,d,Y],[6,m,b,c,f,d,U],[6,m,b,c,f,d,y],[6,m,b,c,f,18446473641093696010,e],[6,m,b,c,f,Z,e],[6,m,b,c,f,V,e],[6,m,b,c,f,x,e],[6,m,b,c,a6,d,e],[6,m,b,c,a7,d,e],[6,m,b,c,j,g,e],[6,m,b,c,a5,d,e],[6,m,b,c,k,g,d],[6,m,b,c,a4,d,e],[6,m,b,c,g,d,e],[6,m,b,n,a,f,d,e],[6,m,b,n,f,d,e],[6,m,c,o,a,f,d,e],[6,m,c,o,f,d,e],[6,1085102592571211775,b,c,a,f,d,e],[6,1085102592586878975,b,c,a,f,d,e]]
def K_69 : List ℕ := [6,1085102593379614527,b,c,a,f,d,e]
def S_69 : List (List ℕ) := [[6,1085102593918590815,b,c,a,f,d,e],[6,1085102596613472255,b,c,a,f,d,e],[6,1085102596613472255,b,c,a,f,x,e],[6,1085102596613472255,b,c,a,a4,d,e],[6,1085102596613472255,b,c,a,g,d,e],[6,1085103623363301375,b,c,a,f,d,e],[6,1085155575287725887,b,c,a,f,d,e],[6,1085190897098776415,b,c,a,f,d,e],[6,1085367505901322240,1085367506154029055,b,c,a,f,d],[6,1085367505901322240,b,c,C,a,f,d],[6,1085367505901322240,b,c,a,f,d],[6,1085367505901322240,b,c,a,f,d,e],[6,1085367506154029055,b,c,a,f,d,e],[6,1085367506154029055,b,c,a,f,d,y],[6,1085367506154029055,b,c,a,a5,d,e],[6,1085367506154029055,b,c,a,g,d,e],[6,1085367510196289535,b,c,a,f,d,e],[6,1098613597614837567,b,c,a,f,d,e],[6,1107620934310629215,b,c,a,f,d,e],[6,1152640029898506240,b,c,a,f,d,e],[6,1152657617521213440,b,c,a,f,d,e],[6,1152657617789587455,b,c,a,f,d,e],[6,1152657617789587455,b,c,a,g,d,e],[6,1152657621816180735,b,c,a,f,d,e],[6,1152921500580315135,b,c,a,f,d,e],[6,1157442765409226768,b,c,a,f,d,e],[6,1224997790627664128,b,c,a,f,d,e],[6,1229764173535182848,b,c,a,f,d,e],[6,1229782937960972288,b,c,a,f,d,e],[6,1229782938247303441,b,c,D,f,d,e],[6,1229782938247303441,b,c,a2,a,d,e],[6,1229782938247303441,b,c,E,a,f,e],[6,1229782938247303441,b,c,F,a,f,d],[6,1229782938247303441,b,c,a,f,d,e],[6,1229782938247303441,b,c,a,f,d,18446744069700915473],[6,1229782938247303441,b,c,a,f,18446481367739863313,e],[6,1229782938247303441,b,c,a,18379752007034601233,d,e],[6,1229782938247303441,b,c,a,g,d,e],[6,1229782938247303441,b,c,17433981653976478193,f,d,e],[6,1229782938819965747,b,c,a,f,d,e],[6,1229782938819965747,b,n,a,f,d,e],[6,1229782938819965747,b,a,f,d,e],[6,1229782939392628053,b,c,a,f,d,e],[6,1229782942255939583,b,c,F,a,f,d],[6,1229782942255939583,b,c,a,f,d]]
def K_70 : List ℕ := [6,1229782942255939583,b,c,a,f,d,e]
def S_70 : List (List ℕ) := [[6,1229820467671544627,b,c,a,f,d,e],[6,1229857997095785813,b,c,a,f,d,e],[6,1229857997095785813,c,o,a,f,d,e],[6,1229857997095785813,c,a,f,d,e],[6,1230045644216991743,b,c,E,a,f,e],[6,1230045644216991743,b,c,a,f,d,e],[6,1230045644216991743,b,c,a,f,e],[6,1239353233486582067,b,c,a,f,d,e],[6,1248923528725860693,b,c,a,f,d,e],[6,1296775004922253823,b,c,a2,a,d,e],[6,1296775004922253823,b,c,a,f,d,e],[6,1296775004922253823,b,c,a,d,e],[6,1374463283923456787,b,c,a,f,d,e],[6,1519143629599610133,b,c,a,f,d,e],[6,2242545357980376863,b,c,D,f,d,e],[6,2242545357980376863,b,c,a,f,d,e],[6,2242545357980376863,b,c,f,d,e],[6,2314885530818453536,b,c,a,f,d,e],[6,2449995581255328256,b,c,a,f,d,e],[6,2459528347070365696,b,c,a,f,d,e],[6,2459565875921944576,b,c,a,f,d,e],[6,2459565876494606882,a3,c,a,f,d,e],[6,2459565876494606882,b,c,a,f,d,e],[6,2459565876494606882,b,c,a,g,d,e],[6,2459565876494606882,13527612320720337851,c,a,f,d,e],[6,2459565876494606882,c,a,f,d,p,e],[6,2459565878785256106,b,c,a,f,d,e],[6,2459715994191571626,3689573991287357439,c,a,f,d,e],[6,2459715994191571626,b,c,a,f,d,e],[6,2459715994191571626,A,c,a,f,d,e],[6,2459715994191571626,c,a,f,d,e],[6,2497847057451721386,b,c,a,f,d,e],[6,3038287259199220266,b,c,a,f,d,e],[6,3458817291183992832,b,c,a,f,d,e],[6,3472275313511104512,b,c,a,f,d,e],[6,3472328295419215872,b,c,a,f,d,e],[6,3472328296227680304,b,L,c,f,d,e],[6,3472328296227680304,b,c,a,f,d,e],[6,3472328296227680304,b,c,a,18388477864458649392,d,e],[6,3472328296227680304,b,c,a,g,d,e],[6,3472328296227680304,b,c,17578661999652631539,f,d,e]]
def K_71 : List ℕ := [6,3472328299461538032,b,c,a,f,d,e]
def S_71 : List (List ℕ) := [[6,3472540227093983472,b,c,a,f,d,e],[6,3526372316402430192,b,c,a,f,d,e],[6,3617008641903833650,b,c,a,f,d,e],[6,3674937296789962752,b,c,a,f,d,e],[6,3674993371027341312,b,c,a,f,d,e],[6,3674993371882992384,b,J,c,a,d,e],[6,3674993371882992384,b,c,a,f,d,e],[6,3674993371882992384,b,c,a,18389322302273879859,d,e],[6,3674993371882992384,b,c,a,g,d,e],[6,3674993375305596672,b,c,a,f,d,e],[6,3675217672255110912,b,c,a,f,d,e],[6,3684563667122271010,b,c,a,f,d,e],[6,3688504376926679856,b,c,a,f,d,e],[6,3688504376926679856,b,c,a,g,d,e],[6,3688504376926679856,b,a,f,d,e],[6,3688504376926679856,b,a,g,d,e],[6,3689292519746568192,b,c,a,f,d,e],[6,3689292520605548544,b,A,c,a,f,e],[6,3689292520605548544,b,c,a,f,d,e],[6,3689292520605548544,b,c,a,f,18446518897164104499,e],[6,3689292520605548544,b,c,a,f,p,e],[6,3689292520605548544,b,c,a,g,d,e],[6,3689292524041469952,b,c,a,f,d,e],[6,3689330050029789730,b,c,a,f,d,e],[6,3689345503322124336,b,c,a,f,d,e],[6,3689348595698578176,b,c,a,f,d,e],[6,3689348813882916864,b,P,c,a,f,d],[6,3689348813882916864,b,c,B,a,f,d],[6,3689348813882916864,b,c,a,f,d,e],[6,3689348813882916864,b,c,a,f,d,18446744070273577779],[6,3689348813882916864,b,c,a,f,d,S],[6,3689348813882916864,b,c,a,f,d,l],[6,3689348813882916864,b,c,a,f,18446518897164091392,e],[6,3689348813882916864,b,c,a,g,d,e],[6,3689348814455579170,b,c,a,f,d,e],[6,3689348814691381296,b,c,a,f,d,e],[6,3689348814738567936,b,c,a,f,d,e],[6,3689348814741897216,b,c,a,f,d,e],[6,r,s,a,f,d,e],[6,r,s,a,g,d,e],[6,r,i,c,a,f,d,e],[6,r,i,c,a,g,d,e]]
def K_72 : List ℕ := [6,r,i,a,f,d,e]
def S_72 : List (List ℕ) := [[6,r,i,a,g,d,e],[6,r,b,h,a,f,d,e],[6,r,b,h,a,g,d,e],[6,r,b,c,D,f,d,e],[6,r,b,c,a2,a,d,e],[6,r,b,c,E,a,f,e],[6,r,b,c,F,a,f,d],[6,r,b,c,a,17578661995559780352,f,d],[6,r,b,c,a,W,f,d],[6,r,b,c,a,X,f,e],[6,r,b,c,a,M,d,e],[6,r,b,c,a,N,d,e],[6,r,b,c,a,f,j,e],[6,r,b,c,a,f,k,d],[6,r,b,c,a,f,d,e],[6,r,b,c,a,f,d,Y],[6,r,b,c,a,f,d,U],[6,r,b,c,a,f,d,y],[6,r,b,c,a,f,18446518897164091392,e],[6,r,b,c,a,f,Z,e],[6,r,b,c,a,f,V,e],[6,r,b,c,a,f,x,e],[6,r,b,c,a,18388477864458649392,d,e],[6,r,b,c,a,a6,d,e],[6,r,b,c,a,a7,d,e],[6,r,b,c,a,j,g,e],[6,r,b,c,a,a5,d,e],[6,r,b,c,a,k,g,d],[6,r,b,c,a,a4,d,e],[6,r,b,c,a,g,d,e],[6,r,b,D,f,d,e],[6,r,b,a2,a,d,e],[6,r,b,E,a,f,e],[6,r,b,F,a,f,d],[6,r,b,n,a,f,d,e],[6,r,b,a,b9,d,e],[6,r,b,a,17578661995559780352,f,d],[6,r,b,a,W,f,d]]
def K_73 : List ℕ := [6,r,b,a,X,f,e]
def S_73 : List (List ℕ) := [[6,r,b,a,M,d,e],[6,r,b,a,N,d,e],[6,r,b,a,f,j,e],[6,r,b,a,f,k,d],[6,r,b,a,f,d,e],[6,r,b,a,f,d,Y],[6,r,b,a,f,d,U],[6,r,b,a,f,d,y],[6,r,b,a,f,18446518897164091392,e],[6,r,b,a,f,Z,e],[6,r,b,a,f,V,e],[6,r,b,a,f,x,e],[6,r,b,a,18388477864458649392,d,e],[6,r,b,a,a6,d,e],[6,r,b,a,a7,d,e],[6,r,b,a,j,g,e],[6,r,b,a,a5,d,e],[6,r,b,a,k,g,d],[6,r,b,a,a4,d,e],[6,r,b,a,g,d,e]]
def K_74 : List ℕ := [6,r,c,o,a,f,d,e]
def S_74 : List (List ℕ) := [[6,r,o,a,f,d,e],[6,3689348814741962751,b,c,a,f,d,e],[6,3689348814755279871,b,c,a,f,d,e],[6,3689348814944026431,b,c,a,f,d,e],[6,3689348815887234935,b,c,a,f,d,e],[6,3689348818177884159,b,c,a,f,d,e],[6,3689348818177884159,b,c,a,g,d,e],[6,3689349690915238911,b,c,a,f,d,e],[6,3689362060421054271,b,c,a,f,d,e],[6,3689423873590392695,b,c,a,f,d,e],[6,3689573990428311552,3689573991287357439,b,c,a,f,d],[6,3689573990428311552,b,A,c,a,f,d],[6,3689573990428311552,b,c,a,f,d],[6,3689573990428311552,b,c,a,f,d,e],[6,3689573991287357439,b,c,a,f,d,e],[6,3689573991287357439,b,c,a,f,d,U],[6,3689573991287357439,b,c,a,g,d,e],[6,3689573991287357439,c,o,a,f,d,e],[6,3689573994723278847,b,c,a,f,d,e],[6,3692726566002832191,b,h,a,f,d,e],[6,3692726566002832191,b,h,a,g,d,e],[6,3692726566002832191,b,c,a,f,d,e],[6,3692726566002832191,b,c,a,g,d,e],[6,3692726566002832191,b,a,f,d,e],[6,3692726566002832191,b,a,g,d,e],[6,3708489405220467575,b,c,a,f,d,e],[6,3746713415867891712,b,c,a,f,d,e],[6,3746770585305219072,b,c,a,f,d,e],[6,3746770586177582079,b,c,a,f,d,e],[6,3746770586177582079,b,c,a,g,d,e],[6,3746770589600186367,b,c,a,f,d,e],[6,3746994886549700607,b,c,a,f,d,e],[6,3978709506094217015,b,c,a,f,d,e],[6,4539697694678990592,4557430888798830399,b,c,a,d,e],[6,4539697694678990592,b,L,c,a,d,e],[6,4539697694678990592,b,c,a,f,d,e],[6,4539697694678990592,b,c,a,d,e],[6,4557361348983324672,b,c,a,f,d,e],[6,4557430887737720832,b,c,a,f,d,e],[6,4557430888798830399,b,c,a,f,d,e],[6,4557430888798830399,b,c,a,a7,d,e]]
def K_75 : List ℕ := [6,4557430888798830399,b,c,a,g,d,e]
def S_75 : List (List ℕ) := [[6,4557430892032688127,b,c,a,f,d,e],[6,4557642819665133567,b,c,a,f,d,e],[6,4611474908973580287,b,c,a,f,d,e],[6,4629771061636907072,b,c,a,f,d,e],[6,4899991162510656512,b,c,a,f,d,e],[6,4919056694140731392,b,c,a,f,d,e],[6,4919131751843889152,b,c,a,f,d,e],[6,4919131752989213764,a3,b,a,f,d,e],[6,4919131752989213764,b,c,a,f,d,e],[6,4919131752989213764,b,c,a,g,d,e],[6,4919131752989213764,b,15987178197214944733,a,f,d,e],[6,4919131752989213764,b,a,f,d,e,q],[6,4919131755279862988,6148914694099828735,b,a,f,d,e],[6,4919131755279862988,z,b,a,f,d,e],[6,4919131755279862988,b,c,a,f,d,e],[6,4919131755279862988,b,a,f,d,e],[6,4919281870686178508,b,c,a,f,d,e],[6,4957412933946328268,b,c,a,f,d,e],[6,5497853135693827148,b,c,a,f,d,e],[6,5764695485306654720,b,c,a,f,d,e],[6,5787125522518507520,b,c,a,f,d,e],[6,5787213825698693120,b,c,a,f,d,e],[6,5787213827046133840,K,b,c,f,d,e],[6,5787213827046133840,b,c,a,f,d,e],[6,5787213827046133840,b,c,a,18397485201154441040,d,e],[6,5787213827046133840,b,c,a,g,d,e],[6,5787213827046133840,b,c,17723342345328784885,f,d,e],[6,5787213829741015280,b,c,a,f,d,e],[6,5787390436101386480,b,c,a,f,d,e],[6,5832250510525092080,b,c,a,f,d,e],[6,6076574518398440532,b,c,a,f,d,e],[6,6124895494649937920,b,c,a,f,d,e],[6,6124988951712235520,b,c,a,f,d,e],[6,6124988953138320640,I,b,c,a,d,e],[6,6124988953138320640,b,c,a,f,d,e],[6,6124988953138320640,b,c,a,18398892597513158485,d,e],[6,6124988953138320640,b,c,a,g,d,e],[6,6124988955990490880,b,c,a,f,d,e],[6,6125175870115086080,b,c,a,f,d,e],[6,6144129543616877892,b,c,a,f,d,e],[6,6147507294877799760,b,c,a,f,d,e],[6,6147507294877799760,b,c,a,g,d,e],[6,6147507294877799760,c,a,f,d,e],[6,6147507294877799760,c,a,g,d,e]]
def K_76 : List ℕ := [6,6148820866244280320,b,c,a,f,d,e]
def S_76 : List (List ℕ) := [[6,6148820867675914240,O,b,c,a,f,e],[6,6148820867675914240,b,c,C,a,f,e],[6,6148820867675914240,b,c,a,f,d,e],[6,6148820867675914240,b,c,a,f,d,18446744070846218240],[6,6148820867675914240,b,c,a,f,18446556426588345685,e],[6,6148820867675914240,b,c,a,f,T,e],[6,6148820867675914240,b,c,a,f,e,l],[6,6148820867675914240,b,c,a,g,d,e],[6,6148820870539182080,6148914694099828735,b,c,a,f,e],[6,6148820870539182080,z,b,c,a,f,e],[6,6148820870539182080,b,c,a,f,d,e],[6,6148820870539182080,b,c,a,f,e],[6,6148895926524396612,b,c,a,f,d,e],[6,6148909172203540560,b,c,a,f,d,e],[6,6148914326164296960,b,c,a,f,d,e],[6,6148914689804861440,z,b,c,a,f,d],[6,6148914689804861440,b,c,a,f,d,e],[6,6148914689804861440,b,c,a,f,d,18446744070846240085],[6,6148914689804861440,b,c,a,f,d,q],[6,6148914689804861440,b,c,a,g,d,e],[6,6148914690950186052,b,c,a,f,d,e],[6,6148914691152302160,b,c,a,f,d,e],[6,6148914691230946560,b,c,a,f,d,e],[6,6148914691236495360,b,c,a,f,d,e],[6,s,i,c,a,f,d,e],[6,s,i,c,a,g,d,e],[6,s,b,h,a,f,d,e],[6,s,b,h,a,g,d,e],[6,s,b,c,D,f,d,e],[6,s,b,c,a2,a,d,e],[6,s,b,c,E,a,f,e],[6,s,b,c,F,a,f,d],[6,s,b,c,a,17723071912712929280,f,e],[6,s,b,c,a,W,f,d],[6,s,b,c,a,X,f,e],[6,s,b,c,a,M,d,e],[6,s,b,c,a,N,d,e],[6,s,b,c,a,f,j,e],[6,s,b,c,a,f,k,d],[6,s,b,c,a,f,d,e],[6,s,b,c,a,f,d,18446744070846218240],[6,s,b,c,a,f,d,Y],[6,s,b,c,a,f,d,U],[6,s,b,c,a,f,d,y],[6,s,b,c,a,f,Z,e],[6,s,b,c,a,f,V,e]]
def K_77 : List ℕ := [6,s,b,c,a,f,x,e]
def S_77 : List (List ℕ) := [[6,s,b,c,a,18397485201154441040,d,e],[6,s,b,c,a,a6,d,e],[6,s,b,c,a,a7,d,e],[6,s,b,c,a,j,g,e],[6,s,b,c,a,a5,d,e],[6,s,b,c,a,k,g,d],[6,s,b,c,a,a4,d,e],[6,s,b,c,a,g,d,e],[6,s,b,n,a,f,d,e],[6,s,h,a,f,d,e],[6,s,h,a,g,d,e],[6,s,c,D,f,d,e],[6,s,c,a2,a,d,e],[6,s,c,E,a,f,e],[6,s,c,o,a,f,d,e],[6,s,c,F,a,f,d],[6,s,c,a,b9,d,e],[6,s,c,a,17723071912712929280,f,e],[6,s,c,a,W,f,d],[6,s,c,a,X,f,e],[6,s,c,a,M,d,e],[6,s,c,a,N,d,e],[6,s,c,a,f,j,e],[6,s,c,a,f,k,d],[6,s,c,a,f,d,e],[6,s,c,a,f,d,18446744070846218240]]
def K_78 : List ℕ := [6,s,c,a,f,d,Y]
def S_78 : List (List ℕ) := [[6,s,c,a,f,d,U],[6,s,c,a,f,d,y],[6,s,c,a,f,Z,e],[6,s,c,a,f,V,e],[6,s,c,a,f,x,e],[6,s,c,a,18397485201154441040,d,e],[6,s,c,a,a6,d,e],[6,s,c,a,a7,d,e],[6,s,c,a,j,g,e],[6,s,c,a,a5,d,e],[6,s,c,a,k,g,d],[6,s,c,a,a4,d,e],[6,s,c,a,g,d,e],[6,s,n,a,f,d,e],[6,6148914691236560895,b,c,a,f,d,e],[6,6148914691247658495,b,c,a,f,d,e],[6,6148914691404947295,b,c,a,f,d,e],[6,6148914691809179511,b,c,a,f,d,e],[6,6148914694099828735,b,c,a,f,d,e],[6,6148914694099828735,b,c,a,f,V,e],[6,6148914694099828735,b,c,a,g,d,e],[6,6148914694099828735,b,n,a,f,d,e],[6,6148915421380957695,b,c,a,f,d,e],[6,6148925729302470495,b,c,a,f,d,e],[6,6148952220660758391,b,c,a,f,d,e],[6,6149102336926023680,b,c,a,f,d,e],[6,6149102338357723135,b,c,a,f,d,e],[6,6149102338357723135,b,c,a,g,d,e]]
def K_79 : List ℕ := [6,6149102341220990975,b,c,a,f,d,e]
def S_79 : List (List ℕ) := [[6,6151729483953952095,i,c,a,f,d,e],[6,6151729483953952095,i,c,a,g,d,e],[6,6151729483953952095,b,c,a,f,d,e],[6,6151729483953952095,b,c,a,g,d,e],[6,6151729483953952095,c,a,f,d,e],[6,6151729483953952095,c,a,g,d,e],[6,6158484986475795831,b,c,a,f,d,e],[6,6196671613727866880,b,c,a,f,d,e],[6,6196766165990113280,b,c,a,f,d,e],[6,6196766167432910335,b,c,a,f,d,e],[6,6196766167432910335,b,c,a,g,d,e],[6,6196766170285080575,b,c,a,f,d,e],[6,6196953084409675775,b,c,a,f,d,e],[6,6293595036912670551,b,c,a,f,d,e],[6,6845575888801652480,6872316419617283935,b,c,a,d,e],[6,6845575888801652480,K,b,c,a,d,e],[6,6845575888801652480,b,c,a,f,d,e],[6,6845575888801652480,b,c,a,d,e],[6,6872211557990727680,b,c,a,f,d,e],[6,6872316418017198080,b,c,a,f,d,e],[6,6872316419617283935,b,c,a,f,d,e],[6,6872316419617283935,b,c,a,a6,d,e],[6,6872316419617283935,b,c,a,g,d,e],[6,6872316422312165375,b,c,a,f,d,e],[6,6872493028672536575,b,c,a,f,d,e],[6,6917353103096242175,b,c,a,f,d,e],[6,8102099357864587376,b,c,a,f,d,e],[6,8574984534393648896,b,c,a,f,d,e],[6,8608349214746279936,8608480567731124087,b,c,a,f,e],[6,8608349214746279936,a3,b,c,a,f,e],[6,8608349214746279936,b,c,a,f,d,e],[6,8608349214746279936,b,c,a,f,e],[6,8608480565726806016,8608480567731124087,b,c,a,f,d],[6,8608480565726806016,a3,b,c,a,f,d],[6,8608480565726806016,b,c,a,f,d],[6,8608480565726806016,b,c,a,f,d,e],[6,8608480567731124087,b,c,a,f,d,e],[6,8608480567731124087,b,c,a,f,d,Y],[6,8608480567731124087,b,c,a,f,Z,e],[6,8608480567731124087,b,c,a,g,d,e],[6,8608480570021773311,b,c,a,f,d,e]]
def K_80 : List ℕ := [6,8608630685428088831,b,c,a,f,d,e]
def S_80 : List (List ℕ) := [[6,8646761748688238591,b,c,a,f,d,e],[6,9187201950435737471,b,c,a,f,d,e],[6,9223512776490647552,b,c,a,f,d,e],[6,9259400836029612032,b,c,a,f,d,e],[6,9259542121117908992,b,c,a,f,d,e],[6,9259542123273814144,b,c,a,f,d,e],[6,9259542123273814144,b,c,a,f,d,18446744071570489472],[6,9259542123273814144,b,c,a,f,d,Y],[6,9259542123273814144,b,c,a,f,18446603890271944832,e],[6,9259542123273814144,b,c,a,f,Z,e],[6,9259542123273814144,b,c,a,18410996206198128512,d,e],[6,9259542123273814144,b,c,a,a6,d,e],[6,9259542123273814144,b,c,a,a7,d,e],[6,9259542123273814144,b,c,a,g,d,e],[6,9799832791439900672,b,c,a,f,d,e],[6,9799982322739576832,b,c,a,f,d,e],[6,9799982325021313024,b,c,a,f,d,e],[6,9799982325021313024,b,c,a,f,d,18446744071696320512],[6,9799982325021313024,b,c,a,f,d,Y],[6,9799982325021313024,b,c,a,f,18446612136609155072,e],[6,9799982325021313024,b,c,a,f,Z,e],[6,9799982325021313024,b,c,a,g,d,e],[6,9799982325021313024,b,c,g1,f,d,e],[6,9836011671804479616,i,c,a,f,d,e],[6,9836011671804479616,i,c,a,g,d,e],[6,9836011671804479616,b,h,a,f,d,e],[6,9836011671804479616,b,h,a,g,d,e],[6,9836011671804479616,b,c,a,f,d,e],[6,9836011671804479616,b,c,a,g,d,e],[6,9838113385990848512,b,c,a,f,d,e],[6,9838113388281462784,b,c,a,f,d,e],[6,9838113388281462784,b,c,a,f,d,18446744071705198592],[6,9838113388281462784,b,c,a,f,d,Y],[6,9838113388281462784,b,c,a,f,d,U],[6,9838113388281462784,b,c,a,f,Z,e],[6,9838113388281462784,b,c,a,g,d,e],[6,9838113388281462784,c,o,a,f,d,e],[6,9838254675525664896,b,c,a,f,d,e],[6,9838262921862875136,b,c,a,f,d,e],[6,9838263503687778304,b,c,a,f,d,e],[6,9838263503687778304,b,c,a,f,d,Y],[6,9838263503687778304,b,c,a,f,18446612720724672512,e],[6,9838263503687778304,b,c,a,f,Z,e],[6,9838263503687778304,b,c,a,f,V,e],[6,9838263503687778304,b,c,a,g,d,e],[6,9838263503687778304,b,n,a,f,d,e],[6,9838263505843683456,b,c,a,f,d,e],[6,9838263505969514496,b,c,a,f,d,e]]
def K_81 : List ℕ := [6,9838263505978392576,b,c,a,f,d,e]
def S_81 : List (List ℕ) := [[6,a3,i,c,a,f,d,e],[6,a3,i,c,a,g,d,e],[6,a3,12297829382304604320,c,a,f,d,e],[6,a3,g6,c,a,f,d,e],[6,a3,b,h,a,f,d,e],[6,a3,b,h,a,g,d,e],[6,a3,b,14757382013288497344,a,f,d,e],[6,a3,b,g7,a,f,d,e],[6,a3,b,c,D,f,d,e],[6,a3,b,c,a2,a,d,e],[6,a3,b,c,E,a,f,e],[6,a3,b,c,F,a,f,d],[6,a3,b,c,a,W,f,d],[6,a3,b,c,a,X,f,e],[6,a3,b,c,a,M,d,e],[6,a3,b,c,a,N,d,e],[6,a3,b,c,a,f,j,e],[6,a3,b,c,a,f,k,d],[6,a3,b,c,a,f,d,e],[6,a3,b,c,a,f,d,18446744071570489472],[6,a3,b,c,a,f,d,18446744071696320512],[6,a3,b,c,a,f,d,18446744071705198592],[6,a3,b,c,a,f,d,Y],[6,a3,b,c,a,f,d,U],[6,a3,b,c,a,f,d,y],[6,a3,b,c,a,f,18446603890271944832,e],[6,a3,b,c,a,f,18446612136609155072,e],[6,a3,b,c,a,f,18446612720724672512,e],[6,a3,b,c,a,f,Z,e],[6,a3,b,c,a,f,Z,Y],[6,a3,b,c,a,f,V,e],[6,a3,b,c,a,f,x,e],[6,a3,b,c,a,18410996206198128512,d,e],[6,a3,b,c,a,a6,d,e],[6,a3,b,c,a,a7,d,e],[6,a3,b,c,a,j,g,e],[6,a3,b,c,a,a5,d,e],[6,a3,b,c,a,k,g,d],[6,a3,b,c,a,a4,d,e],[6,a3,b,c,a,g,d,e],[6,a3,b,c,a,g,d,Y],[6,a3,b,c,a,g,Z,e],[6,a3,b,c,g1,f,d,e],[6,a3,b,c,h2,g,d,e],[6,a3,b,17072280789786094828,a,f,d,e],[6,a3,b,n,a,f,d,e],[6,a3,c,16927600444109941482,a,f,d,e],[6,a3,c,o,a,f,d,e]]
def K_82 : List ℕ := [6,9838263506551089834,b,c,a,f,d,e]
def S_82 : List (List ℕ) := [[6,9838263507123752140,b,c,a,f,d,e],[6,9838263507982745599,b,c,a,f,d],[6,9838263507982745599,b,c,a,f,d,e],[6,9838301035402668714,b,c,a,f,d,e],[6,9838338564826909900,b,c,a,f,d,e],[6,9838394858963271679,b,c,a,f,d,e],[6,9838394858963271679,b,c,a,f,e],[6,9847833801217706154,b,c,a,f,d,e],[6,9857404096456984780,b,c,a,f,d,e],[6,9871759539315902719,b,c,a,f,d,e],[6,9982943851654580874,b,c,a,f,d,e],[6,10127624197330734220,b,c,a,f,d,e],[6,10344644715844964239,b,c,a,f,d,e],[6,11529215048752824320,b,c,a,f,d,e],[6,11529390967928913920,b,c,a,f,d,e],[6,11529390970613309440,b,c,a,f,d,e],[6,11529390970613309440,b,c,a,a6,d,e],[6,11529390970613309440,b,c,a,g,d,e],[6,11565420317396476032,b,c,a,f,d,e],[6,11574251042342174720,b,c,a,f,d,e],[6,h8,b,A,c,a,f,e],[6,h8,b,c,a,f,d,e],[6,h8,b,c,a,f,d,h7],[6,h8,b,c,a,f,d,y],[6,h8,b,c,a,f,18446639212082995360,e],[6,h8,b,c,a,f,p,e],[6,h8,b,c,a,18420002855699152640,d,e],[6,h8,b,c,a,a6,d,e],[6,h8,b,c,a,a5,d,e],[6,h8,b,c,a,g,d,e],[6,h8,b,f8,a,f,d,e],[6,11574392332281217152,b,c,a,f,d,e],[6,11574426966897500160,b,c,a,f,d,e],[6,11574427651397386240,b,c,a,f,d,e],[6,11574427651397386240,b,c,a,f,18446639212082954240,e],[6,11574427651397386240,b,c,a,f,V,e],[6,11574427651397386240,b,c,a,f,x,e],[6,11574427651397386240,b,c,a,18420003542883434240,d,e],[6,11574427651397386240,b,c,a,a6,d,e],[6,11574427651397386240,b,c,a,a4,d,e],[6,11574427651397386240,b,c,a,g,d,e],[6,11574427651397386240,b,i7,a,f,d,e],[6,11574427651397386240,b,n,a,f,d,e],[6,11574427653553291392,b,c,a,f,d,e],[6,11574427654081781760,b,c,a,f,d,e]]
def K_83 : List ℕ := [6,11574427654092226560,b,c,a,f,d,e]
def S_83 : List (List ℕ) := [[6,K,I,L,c,f,d,e],[6,K,I,J,c,a,d,e],[6,K,I,c,a,G,d,e],[6,K,I,c,a,f,d,e],[6,K,I,c,a,a6,d,e],[6,K,I,c,a,g,d,e],[6,K,I,c,e0,f,d,e],[6,K,12288259087233755784,c,a,f,d,e],[6,K,i,c,a,f,d,e],[6,K,i,c,a,a6,d,e],[6,K,i,c,a,g,d,e],[6,K,12297828652328593920,c,a,f,d,e],[6,K,f2,c,a,f,d,e],[6,K,12297829382461893120,c,a,f,d,e],[6,K,b,L,J,f,d,e],[6,K,b,L,c,f,d,e],[6,K,b,L,c,a6,d,e],[6,K,b,L,c,a7,d,e],[6,K,b,L,c,g,d,e],[6,K,b,h,a,f,d,e],[6,K,b,h,a,g,d,e],[6,K,b,c,D,f,d,e],[6,K,b,c,17072020291429597184,a,f,e],[6,K,b,c,a2,a,d,e],[6,K,b,c,E,a,f,e],[6,K,b,c,F,a,f,d],[6,K,b,c,17348130476094714048,f,d,e],[6,K,b,c,b8,f,d,e],[6,K,b,c,B,g,d,e],[6,K,b,c,17361641480329937088,f,d,e],[6,K,b,c,b5,f,d,e],[6,K,b,c,a,W,f,d],[6,K,b,c,a,X,f,e],[6,K,b,c,a,M,d,e],[6,K,b,c,a,N,d,e],[6,K,b,c,a,f,j,e],[6,K,b,c,a,f,k,d],[6,K,b,c,a,f,d,e],[6,K,b,c,a,f,d,18446744071570489472],[6,K,b,c,a,f,d,Y],[6,K,b,c,a,f,d,h7],[6,K,b,c,a,f,d,U],[6,K,b,c,a,f,d,y],[6,K,b,c,a,f,18446603890271944832,e],[6,K,b,c,a,f,Z,e],[6,K,b,c,a,f,18446639212082954240,e],[6,K,b,c,a,f,V,e],[6,K,b,c,a,f,x,e]]
def K_84 : List ℕ := [6,K,b,c,a,18410996206198128512,d,e]
def S_84 : List (List ℕ) := [[6,K,b,c,a,18420002855699152640,d,e],[6,K,b,c,a,18420003542883434240,d,e],[6,K,b,c,a,a6,d,e],[6,K,b,c,a,a7,d,e],[6,K,b,c,a,j,g,e],[6,K,b,c,a,a5,d,e],[6,K,b,c,a,k,g,d],[6,K,b,c,a,a4,d,e],[6,K,b,c,a,g,d,e],[6,K,b,c,17578661999652631539,f,d,e],[6,K,b,c,e0,f,d,e],[6,K,b,c,a0,g,d,e],[6,K,b,c,f,f5,d,e],[6,K,b,c,g,d,R,e],[6,K,b,f8,a,f,d,e],[6,K,b,i7,a,f,d,e],[6,K,b,n,a,f,d,e],[6,K,12321755120571230975,c,a,f,d,e],[6,K,c,o,a,f,d,e],[6,11574427654260697770,b,c,a,f,d,e],[6,11574427655439708400,b,c,a,f,d,e],[6,11574427655692353535,b,c,a,f,d,e],[6,11574438692158220970,b,c,a,f,d,e],[6,11574515958619894000,b,c,a,f,d,e],[6,11574532515718823935,b,c,a,f,d,e],[6,11577242446809702570,b,c,a,f,d,e],[6,11596945995831746800,b,c,a,f,d,e],[6,11601168184907899135,b,c,a,f,d,e],[6,11601168184907899135,b,c,a,d,e],[6,11719107999768421026,b,c,a,f,d,e],[6,12105860519143974912,b,c,a,f,d,e],[6,12144141700101089416,b,c,a,f,d,e],[6,12150897202622933152,b,c,a,f,d,e],[6,12152963597288865792,b,c,a,X,f,e],[6,12152963597288865792,b,c,a,f,d,e],[6,12153113714985830536,b,c,a,f,d,e],[6,12153140206344118432,b,c,a,f,d,e],[6,12153149033967255552,b,c,a,f,d,e],[6,12153149036257904776,b,c,a,f,d,e],[6,12153149036662136992,b,c,a,f,d,e],[6,12153149036796881064,I,c,a,f,d,e],[6,12153149036796881064,z,c,a,f,d,e],[6,12153149036796881064,b,c,a,X,f,e],[6,12153149036796881064,b,c,a,f,d,e],[6,12153149036796881064,b,c,a,g,d,e],[6,12249790986447749120,b,c,a,f,d,e]]
def K_85 : List ℕ := [6,12249790989299875840,b,c,a,f,d,e]
def S_85 : List (List ℕ) := [[6,12249790989299875840,b,c,a,g,d,e],[6,12249940522881288192,b,c,a,f,d,e],[6,12249966911160360960,b,c,a,f,d,e],[6,h9,b,J,c,a,d,e],[6,h9,b,c,B,a,f,d],[6,h9,b,c,a,f,d,e],[6,h9,b,c,a,f,d,l],[6,h9,b,c,a,f,18446649520004464640,e],[6,h9,b,c,a,f,V,e],[6,h9,b,c,a,g,d,e],[6,h9,b,c,c2,f,d,e],[6,h9,b,g8,a,f,d,e],[6,h9,b,n,a,f,d,e],[6,12249977905706207232,b,c,a,N,d,e],[6,12249977905706207232,b,c,a,f,d,e],[6,12249977906108866560,b,c,a,f,d,e],[6,12249977906276597760,b,c,a,f,d,e],[6,I,i,c,a,f,d,e],[6,I,i,c,a,g,d,e],[6,I,12297818344407081120,c,a,f,d,e],[6,I,12297829382304604320,c,a,f,d,e],[6,I,b,L,J,a,d,e],[6,I,b,i0,c,a,d,e],[6,I,b,J,c,a,d,e],[6,I,b,h,c,a,d,e],[6,I,b,h,a,f,d,e],[6,I,b,h,a,g,d,e],[6,I,b,h,a,d,e],[6,I,b,c,D,f,d,e],[6,I,b,c,a2,a,d,e],[6,I,b,c,E,a,f,e],[6,I,b,c,F,a,f,d],[6,I,b,c,C,a,G,e],[6,I,b,c,a,h4,f,d],[6,I,b,c,a,W,f,d],[6,I,b,c,a,18158790778715962368,d,e],[6,I,b,c,a,d9,d,e],[6,I,b,c,a,X,f,e],[6,I,b,c,a,G,d,e],[6,I,b,c,a,G,e,l],[6,I,b,c,a,M,d,e],[6,I,b,c,a,18374910784321932288,d,e],[6,I,b,c,a,18374950366740541440,d,e],[6,I,b,c,a,N,d,e],[6,I,b,c,a,18374966859414896640,d,e],[6,I,b,c,a,f,j,e]]
def K_86 : List ℕ := [6,I,b,c,a,f,k,d]
def S_86 : List (List ℕ) := [[6,I,b,c,a,f,d,e],[6,I,b,c,a,f,d,18446744071696320512],[6,I,b,c,a,f,d,Y],[6,I,b,c,a,f,d,U],[6,I,b,c,a,f,d,y],[6,I,b,c,a,f,18446612136609155072,e],[6,I,b,c,a,f,Z,e],[6,I,b,c,a,f,18446649520004464640,e],[6,I,b,c,a,f,V,e],[6,I,b,c,a,f,x,e],[6,I,b,c,a,18374967954631622655,d,e],[6,I,b,c,a,18389322302273879859,d,e],[6,I,b,c,a,a6,d,e],[6,I,b,c,a,a7,d,e],[6,I,b,c,a,j,g,e],[6,I,b,c,a,j,d,e],[6,I,b,c,a,j,e],[6,I,b,c,a,f5,d,e],[6,I,b,c,a,a5,d,e],[6,I,b,c,a,k,g,d],[6,I,b,c,a,a4,d,e],[6,I,b,c,a,g,d,e],[6,I,b,c,g1,f,d,e],[6,I,b,c,c2,f,d,e],[6,I,b,g8,a,f,d,e],[6,I,b,n,a,f,d,e],[6,I,12659530246663417775,c,a,f,d,e],[6,I,c,o,a,f,d,e],[6,I,c,17216961134316923562,a,f,d,e],[6,12249977906287782570,b,c,a,f,d,e],[6,12249977907702726400,b,c,a,f,d,e],[6,12249977907719438335,b,c,a,f,d,e],[6,12249978636421081770,b,c,a,f,d,e],[6,12250071364765024000,b,c,a,f,d,e],[6,12250072459981684735,b,c,a,f,d,e],[6,12252792698994076170,b,c,a,f,d,e],[6,12259548201515919906,b,c,a,f,d,e],[6,12286007253059807872,b,c,a,f,d,e],[6,12286007253059807872,b,c,a,a7,d,e],[6,12288071586141437952,b,c,a,f,d,e],[6,12288221703838402696,b,c,a,f,d,e],[6,12288258503118203392,b,c,a,f,d,e],[6,12288259084372672512,b,c,a,f,d,e],[6,12288259086663321736,b,c,a,f,d,e],[6,12288259087224842752,b,c,a,f,d,e],[6,12288259087233755784,b,c,a,f,d,e]]
def K_87 : List ℕ := [6,12288259087233755784,b,c,a,g,d,e]
def S_87 : List (List ℕ) := [[6,12288259087233755784,c,w,a,f,d,e],[6,12294826985584066560,i,c,a,f,d,e],[6,12294826985584066560,i,c,a,g,d,e],[6,12294826985584066560,b,c,a,f,j,e],[6,12294826985584066560,b,c,a,f,d,e],[6,12294826985584066560,b,c,a,j,g,e],[6,12294826985584066560,b,c,a,g,d,e],[6,12295003594639319200,b,c,a,f,d,e],[6,12295013902560832000,b,c,a,f,d,e],[6,12295013902560832000,b,c,a,a5,d,e],[6,12295014586892943360,i,c,a,f,d,e],[6,12295014586892943360,i,c,a,g,d,e],[6,12295014586892943360,b,c,a,f,k,d],[6,12295014586892943360,b,c,a,f,d,e],[6,12295014586892943360,b,c,a,k,g,d],[6,12295014586892943360,b,c,a,g,d,e],[6,12295014589587824800,b,c,a,f,d,e],[6,12295014589745113600,b,c,a,f,d,e],[6,12295014589745113600,b,c,a,a4,d,e],[6,i,i,c,a,f,d,e],[6,i,i,c,a,g,d,e],[6,i,O,c,a,f,d,e],[6,i,O,c,a,g,d,e],[6,i,z,c,a,f,d,e],[6,i,z,c,a,g,d,e],[6,i,b,J,c,a,d,e],[6,i,b,h,c,a,d,e],[6,i,b,h,a,f,d,e],[6,i,b,h,a,g,d,e],[6,i,b,h,a,d,e],[6,i,b,c,a,G,d,e],[6,i,b,c,a,f,j,e],[6,i,b,c,a,f,k,d],[6,i,b,c,a,f,d,e],[6,i,b,c,a,a6,d,e],[6,i,b,c,a,j,g,e],[6,i,b,c,a,j,d,e],[6,i,b,c,a,j,e],[6,i,b,c,a,k,g,d],[6,i,b,c,a,g,d,e],[6,i,L,c,a,f,d,e],[6,i,L,c,a,g,d,e],[6,i,J,c,a,f,d,e],[6,i,J,c,a,g,d,e],[6,i,J,c,a,d,e]]
def K_88 : List ℕ := [6,i,h,c,a,f,d,e]
def S_88 : List (List ℕ) := [[6,i,h,c,a,g,d,e],[6,i,h,c,a,d,e],[6,i,h,a,f,g,d,e],[6,i,h,a,f,d,e],[6,i,h,a,g,d,e],[6,i,h,a,d,e],[6,i,A,c,a,f,d,e],[6,i,A,c,a,g,d,e],[6,i,P,c,a,f,d,e],[6,i,P,c,a,g,d,e],[6,i,c,c,a,f,d,e],[6,i,c,c,a,g,d,e],[6,i,c,17216398176918761196,a,f,d,e],[6,i,c,17216398176918761196,a,g,d,e],[6,i,c,w,a,f,d,e],[6,i,c,w,a,g,d,e],[6,i,c,b4,a,f,d,e],[6,i,c,b4,a,g,d,e],[6,i,c,C,a,f,d,e],[6,i,c,C,a,g,d,e],[6,i,c,B,a,f,d,e],[6,i,c,B,a,g,d,e],[6,i,c,a,a,f,d,e],[6,i,c,a,a,g,d,e],[6,i,c,a,e0,f,d,e],[6,i,c,a,e0,g,d,e],[6,i,c,a,a0,f,d,e],[6,i,c,a,a0,g,d,e],[6,i,c,a,a1,f,d,e],[6,i,c,a,a1,g,d,e],[6,i,c,a,G,f,d,e],[6,i,c,a,G,g,d,e],[6,i,c,a,G,d,e],[6,i,c,a,H,f,d,e],[6,i,c,a,H,g,d,e],[6,i,c,a,f,f,d,e],[6,i,c,a,f,a6,d,e],[6,i,c,a,f,a8,d,e],[6,i,c,a,f,a9,d,e],[6,i,c,a,f,j,g,e],[6,i,c,a,f,j,d,e]]
def K_89 : List ℕ := [6,i,c,a,f,j,e]
def S_89 : List (List ℕ) := [[6,i,c,a,f,k,g,d],[6,i,c,a,f,k,d],[6,i,c,a,f,k,d,e],[6,i,c,a,f,g,d,e],[6,i,c,a,f,d0,d,e],[6,i,c,a,f,d1,d,e],[6,i,c,a,f,b1,d,e],[6,i,c,a,f,d,d,e],[6,i,c,a,f,d,18446650207199275680,e],[6,i,c,a,f,d,p,e],[6,i,c,a,f,d,T,e],[6,i,c,a,f,d,R,e],[6,i,c,a,f,d,b2,e],[6,i,c,a,f,d,e2,e],[6,i,c,a,f,d,e],[6,i,c,a,f,d,e,e],[6,i,c,a,f,d,e,18446744072277240480],[6,i,c,a,f,d,e,S],[6,i,c,a,f,d,e,q],[6,i,c,a,f,d,e,Q],[6,i,c,a,f,d,e,b3],[6,i,c,a,f,d,e,e3],[6,i,c,a,f,d,e,l],[6,i,c,a,a6,g,d,e],[6,i,c,a,a6,d,e],[6,i,c,a,a8,g,d,e],[6,i,c,a,a9,g,d,e],[6,i,c,a,j,g,d,e],[6,i,c,a,j,g,e],[6,i,c,a,j,d,e],[6,i,c,a,j,e],[6,i,c,a,k,g,d],[6,i,c,a,k,g,d,e],[6,i,c,a,g,g,d,e],[6,i,c,a,g,d0,d,e],[6,i,c,a,g,d1,d,e],[6,i,c,a,g,b1,d,e],[6,i,c,a,g,d,d,e]]
def K_90 : List ℕ := [6,i,c,a,g,d,18446650207199275680,e]
def S_90 : List (List ℕ) := [[6,i,c,a,g,d,p,e],[6,i,c,a,g,d,T,e],[6,i,c,a,g,d,R,e],[6,i,c,a,g,d,b2,e],[6,i,c,a,g,d,e2,e],[6,i,c,a,g,d,e],[6,i,c,a,g,d,e,e],[6,i,c,a,g,d,e,18446744072277240480],[6,i,c,a,g,d,e,S],[6,i,c,a,g,d,e,q],[6,i,c,a,g,d,e,Q],[6,i,c,a,g,d,e,b3],[6,i,c,a,g,d,e,e3],[6,i,c,a,g,d,e,l],[6,d6,b,c,a,f,d,e],[6,d6,b,c,a,g,d,e],[6,d6,c,a,a1,f,d,e],[6,d6,c,a,f,a9,d,e],[6,d6,c,a,f,g,d,e],[6,d6,c,a,f,d1,d,e],[6,d6,c,a,f,d,e],[6,d6,c,a,g,d1,d,e],[6,d6,c,a,g,d,e],[6,12297641732488560640,b,c,a,f,d,e],[6,12297641732488560640,b,c,a,f,V,e],[6,12297641732488560640,b,c,a,g,d,e],[6,12297641732488560640,b,17216923605465353420,a,f,d,e],[6,12297641732488560640,b,n,a,f,d,e],[6,12297641734779174912,b,c,a,f,d,e],[6,12297641735183400960,b,c,a,f,d,e],[6,12297641735340687360,b,c,a,f,d,e],[6,O,z,c,a,f,p,e],[6,O,f2,c,a,f,d,e],[6,O,b,h,a,f,d,e],[6,O,b,h,a,g,d,e],[6,O,b,A,c,a,f,e],[6,O,b,A,c,a,f,U],[6,O,b,A,c,a,g,e],[6,O,b,f3,c,a,f,e],[6,O,b,c,D,f,d,e],[6,O,b,c,a2,a,d,e],[6,O,b,c,E,a,f,e],[6,O,b,c,o,a,f,e]]
def K_91 : List ℕ := [6,O,b,c,F,a,f,d]
def S_91 : List (List ℕ) := [[6,O,b,c,a,W,f,d],[6,O,b,c,a,X,f,e],[6,O,b,c,a,M,d,e],[6,O,b,c,a,M,p,e],[6,O,b,c,a,N,d,e],[6,O,b,c,a,f,18432107379212156928,e],[6,O,b,c,a,f,j,e],[6,O,b,c,a,f,k,d],[6,O,b,c,a,f,i1,e],[6,O,b,c,a,f,d,e],[6,O,b,c,a,f,d,18446744071705198592],[6,O,b,c,a,f,d,Y],[6,O,b,c,a,f,d,h7],[6,O,b,c,a,f,d,U],[6,O,b,c,a,f,d,y],[6,O,b,c,a,f,18446518897164104499,e],[6,O,b,c,a,f,Z,e],[6,O,b,c,a,f,18446639212082995360,e],[6,O,b,c,a,f,18446649520004508160,e],[6,O,b,c,a,f,V,e],[6,O,b,c,a,f,p,e],[6,O,b,c,a,f,x,e],[6,O,b,c,a,18420002855699152640,d,e],[6,O,b,c,a,a6,d,e],[6,O,b,c,a,a7,d,e],[6,O,b,c,a,j,g,e],[6,O,b,c,a,a5,d,e],[6,O,b,c,a,k,g,d],[6,O,b,c,a,a4,d,e],[6,O,b,c,a,g,d,e],[6,O,b,c,a,g,p,e],[6,O,b,f8,a,f,d,e],[6,O,b,17216923605465353420,a,f,d,e],[6,O,b,n,a,f,d,e],[6,O,A,c,o,a,f,e],[6,O,c,o,a,f,d,e],[6,O,c,o,a,f,e],[6,O,c,w,a,f,p,e],[6,12297641735351872170,b,c,a,f,d,e],[6,12297641736783462400,b,c,a,f,d,e],[6,12297641736783527935,b,c,a,f,d,e],[6,12297642465496268970,b,c,a,f,d,e],[6,12297652773417781770,b,c,a,f,d,e],[6,12297679264776069666,b,c,a,f,d,e],[6,12297783022596030592,b,c,a,f,d,e],[6,12297791268933240832,b,c,a,f,d,e]]
def K_92 : List ℕ := [6,12297791850185490432,b,c,a,f,d,e]
def S_92 : List (List ℕ) := [[6,12297791852476139656,b,c,a,f,d,e],[6,12297791853048758272,b,c,a,f,d,e],[6,12297791853048793224,z,c,a,f,d,e],[6,12297791853048793224,b,A,c,a,f,e],[6,12297791853048793224,b,c,a,f,d,e],[6,12297791853048793224,b,c,a,f,Z,e],[6,12297791853048793224,b,c,a,f,p,e],[6,12297791853048793224,b,c,a,g,d,e],[6,12297817657212313600,b,c,a,f,d,e],[6,12297818341543772160,b,c,a,f,d,e],[6,12297818344238653600,b,c,a,f,d,e],[6,12297818344407040000,b,c,a,f,d,e],[6,12297818344407040000,b,c,a,f,x,e],[6,12297818344407081120,b,c,a,f,d,e],[6,12297818344407081120,b,c,a,g,d,e],[6,12297827174859843752,b,c,a,f,d,e],[6,12297828649465282560,b,c,a,f,d,e],[6,12297828652317452800,b,c,a,f,d,e],[6,12297828652328550400,b,c,a,f,d,e],[6,12297828652328593920,b,c,a,f,d,e],[6,12297828652328593920,b,c,a,g,d,e],[6,12297829236444146312,b,c,a,f,d,e],[6,f0,b,c,a,f,d,e],[6,f0,b,c,a,g,d,e],[6,f0,c,a,f,g,d,e],[6,f0,c,a,f,d,R,e],[6,f0,c,a,f,d,b2,e],[6,f0,c,a,f,d,e2,e],[6,f0,c,a,f,d,e],[6,f0,c,a,g,d,e2,e],[6,f0,c,a,g,d,e],[6,z,b,i2,c,a,f,d],[6,z,b,h,a,f,d,e],[6,z,b,h,a,g,d,e],[6,z,b,A,c,a,f,l],[6,z,b,P,c,a,f,d],[6,z,b,P,c,a,f,V],[6,z,b,P,c,a,g,d],[6,z,b,P,n,a,f,d],[6,z,b,14757395257822316680,c,a,f,d],[6,z,b,g7,c,a,f,d],[6,z,b,c,D,f,d,e],[6,z,b,c,d8,a,d,e],[6,z,b,c,a2,a,d,e],[6,z,b,c,E,a,f,e]]
def K_93 : List ℕ := [6,z,b,c,F,a,f,d]
def S_93 : List (List ℕ) := [[6,z,b,c,17216961134316923562,a,f,d],[6,z,b,c,B,a,f,d],[6,z,b,c,B,a,f,V],[6,z,b,c,B,a,f,x],[6,z,b,c,B,a,a4,d],[6,z,b,c,B,a,g,d],[6,z,b,c,b7,a,f,d],[6,z,b,c,b5,a,f,d],[6,z,b,c,a,W,f,d],[6,z,b,c,a,18085043208171727530,f,d],[6,z,b,c,a,X,f,e],[6,z,b,c,a,18229723550950883328,f,d],[6,z,b,c,a,G,f,l],[6,z,b,c,a,M,d,e],[6,z,b,c,a,N,d,e],[6,z,b,c,a,f,18432388626559008768,d],[6,z,b,c,a,f,j,e],[6,z,b,c,a,f,k,d],[6,z,b,c,a,f,d,18446687775278235648],[6,z,b,c,a,f,d,18446687779573137408],[6,z,b,c,a,f,d,18446727512315658240],[6,z,b,c,a,f,d,x],[6,z,b,c,a,f,d,e],[6,z,b,c,a,f,d,18446744069667229455],[6,z,b,c,a,f,d,18446744070273577779],[6,z,b,c,a,f,d,Y],[6,z,b,c,a,f,d,18446744072109465760],[6,z,b,c,a,f,d,18446744072266754560],[6,z,b,c,a,f,d,18446744072277852160],[6,z,b,c,a,f,d,S],[6,z,b,c,a,f,d,U],[6,z,b,c,a,f,d,y],[6,z,b,c,a,f,d,18446744073692774400],[6,z,b,c,a,f,d,l],[6,z,b,c,a,f,d,18446744073709529770],[6,z,b,c,a,f,18446612720724672512,e],[6,z,b,c,a,f,Z,e],[6,z,b,c,a,f,18446639212082954240,e],[6,z,b,c,a,f,18446649520004464640,e],[6,z,b,c,a,f,V,e],[6,z,b,c,a,f,V,S],[6,z,b,c,a,f,V,l],[6,z,b,c,a,f,p,l],[6,z,b,c,a,f,x],[6,z,b,c,a,f,x,e],[6,z,b,c,a,f,R,l]]
def K_94 : List ℕ := [6,z,b,c,a,18420003542883434240,d,e]
def S_94 : List (List ℕ) := [[6,z,b,c,a,a6,d,e],[6,z,b,c,a,a7,d,e],[6,z,b,c,a,j,g,e],[6,z,b,c,a,a5,d,e],[6,z,b,c,a,k,g,d],[6,z,b,c,a,a4,d,e],[6,z,b,c,a,g,d,e],[6,z,b,c,a,g,d,S],[6,z,b,c,a,g,d,l],[6,z,b,c,a,g,V,e],[6,z,b,c,c2,f,d,e],[6,z,b,c,e6,g,d,e],[6,z,b,i7,a,f,d,e],[6,z,b,d8,n,a,d,e],[6,z,b,g8,a,f,d,e],[6,z,b,17216923605465353420,a,f,d,e],[6,z,b,F,n,a,f,d],[6,z,b,n,B,a,f,d],[6,z,b,n,a,f,d,e],[6,z,b,n,a,f,d,S],[6,z,b,n,a,f,d,l],[6,z,b,n,a,f,V,e],[6,z,b,n,a,g,d,e],[6,z,c,o,a,f,d,e],[6,12297829379609766570,b,c,a,f,d,e],[6,12297829379620864170,b,c,a,f,d,e],[6,12297829379778152970,b,c,a,f,d,e],[6,12297829380182385186,b,c,a,f,d,e],[6,12297829381765628032,b,c,a,f,d,e],[6,12297829381891459072,b,c,a,f,d,e],[6,12297829381900337152,b,c,a,f,d,e],[6,12297829381900337152,b,c,a,f,d,U],[6,f2,b,P,c,a,f,d],[6,f2,b,c,B,a,f,d],[6,f2,b,c,a,N,d,e],[6,f2,b,c,a,f,d,e],[6,f2,b,c,a,f,d,Y],[6,f2,b,c,a,f,d,S],[6,f2,b,c,a,f,d,l],[6,f2,b,c,a,f,18446650250148939912,e],[6,f2,b,c,a,g,d,e],[6,f2,b,n,a,f,d,e],[6,f2,c,w,a,f,d,e],[6,f2,w,a,f,d,e,q],[6,12297829382294118400,b,c,a,f,d,e],[6,12297829382304563200,b,c,a,f,d,e],[6,12297829382304563200,b,c,a,f,d,y],[6,12297829382304604320,b,c,a,f,d,e]]
def K_95 : List ℕ := [6,12297829382304604320,b,c,a,f,d,l]
def S_95 : List (List ℕ) := [[6,12297829382304604320,b,c,a,g,d,e],[6,12297829382304604320,c,a,f,d,p,e],[6,12297829382439348392,b,c,a,f,d,e],[6,12297829382439348392,c,a,a1,f,d,e],[6,12297829382439348392,c,a,f,d,e],[6,12297829382439348392,c,a,f,d,e,q],[6,12297829382439348392,c,a,f,d,e,Q],[6,12297829382439348392,c,a,f,d,e,18446744073659022588],[6,12297829382461849600,b,c,a,f,d,e],[6,12297829382461893120,b,c,a,f,d,e],[6,12297829382461893120,b,c,a,g,d,e],[6,12297829382470806152,b,c,a,f,d,e],[6,f1,b,c,a,f,d,e],[6,f1,b,c,a,g,d,e],[6,f1,c,a,f,g,d,e],[6,f1,c,a,f,d,e],[6,f1,c,a,f,d,e,Q],[6,f1,c,a,f,d,e,b3],[6,f1,c,a,f,d,e,e3],[6,f1,c,a,g,d,e],[6,f1,c,a,g,d,e,e3],[6,g6,b,A,c,a,f,e],[6,g6,b,c,a,f,d,e],[6,g6,b,c,a,f,V,e],[6,g6,b,c,a,f,p,e],[6,g6,b,c,a,g,d,e],[6,g6,c,a,f,d,p,e],[6,g6,c,a,f,p,e],[6,g6,c,a,f,p,e,l],[6,g5,b,c,a,f,d,e],[6,g5,c,a,f,d,T,e],[6,g5,c,a,f,d,e],[6,g5,c,a,f,d,e,q],[6,g5,c,a,f,d,e,l],[6,g5,c,a,f,d,e,18446744073709538508],[6,12297829382473031840,b,c,a,f,d,e],[6,12297829382473034240,b,c,a,f,d,e],[6,b,b,h,a,f,d,e],[6,b,b,h,a,g,d,e],[6,b,b,c,D,f,d,e],[6,b,b,c,a2,a,d,e]]
def K_96 : List ℕ := [6,b,b,c,E,a,f,e]
def S_96 : List (List ℕ) := [[6,b,b,c,F,a,f,d],[6,b,b,c,a,W,f,d],[6,b,b,c,a,X,f,e],[6,b,b,c,a,M,d,e],[6,b,b,c,a,N,d,e],[6,b,b,c,a,f,j,e],[6,b,b,c,a,f,k,d],[6,b,b,c,a,f,d,e],[6,b,b,c,a,f,d,Y],[6,b,b,c,a,f,d,U],[6,b,b,c,a,f,d,y],[6,b,b,c,a,f,Z,e],[6,b,b,c,a,f,V,e],[6,b,b,c,a,f,x,e],[6,b,b,c,a,a6,d,e],[6,b,b,c,a,a7,d,e],[6,b,b,c,a,j,g,e],[6,b,b,c,a,a5,d,e],[6,b,b,c,a,k,g,d],[6,b,b,c,a,a4,d,e],[6,b,b,c,a,g,d,e],[6,b,b,n,a,f,d,e],[6,b,12297829382473056255,c,a,f,d,e],[6,b,12297829382478605055,c,a,f,d,e],[6,b,12297829382557249455,c,a,f,d,e],[6,b,12297829382759365563,c,a,f,d,e],[6,b,12297829383618359022,c,a,f,d,e],[6,b,12297829383820475130,c,a,f,d,e],[6,b,12297829383899119530,c,a,f,d,e],[6,b,12297829383904668330,c,a,f,d,e],[6,b,12297829383904690175,c,a,f,d,e],[6,b,12297829383904690175,c,a,g,d,e],[6,b,12297829747545254655,c,a,f,d,e],[6,b,12297834901506011055,c,a,f,d,e],[6,b,12297848147185155003,c,a,f,d,e],[6,b,12297904441321516782,c,a,f,d,e],[6,b,12297917687000660730,c,a,f,d,e],[6,b,12297922840961417130,c,a,f,d,e],[6,b,12297923203170304000,12297923206033637375,c,a,f,d],[6,b,12297923203170304000,c,a,f,d],[6,b,12297923203170304000,c,a,f,d,e],[6,b,12297923203170369535,c,a,f,d,e],[6,b,12297923203170369535,c,a,f,e],[6,b,12297923206033615530,c,a,f,d,e],[6,b,12297923206033637375,c,a,f,d,e]]
def K_97 : List ℕ := [6,b,12297923206033637375,c,a,g,d,e]
def S_97 : List (List ℕ) := [[6,b,12297923207465271295,c,a,f,d,e],[6,b,e1,c,a,f,d,e],[6,b,e1,c,a,g,d,e],[6,b,12302614530092673723,c,a,f,d,e],[6,b,12316969972951591662,c,a,f,d,e],[6,b,12320347724212513530,c,a,f,d,e],[6,b,12321567108377804800,c,a,f,d,e],[6,b,12321568203594465535,c,a,f,d,e],[6,b,12321754755499010730,c,a,f,d,e],[6,b,12321755117702348800,c,a,f,d,e],[6,b,12321755117719060735,c,a,f,d,e],[6,b,12321755120565660330,c,a,f,d,e],[6,b,12321755120571230975,c,a,f,d,e],[6,b,12321755120571230975,c,a,g,d,e],[6,b,12321755121997316095,c,a,f,d,e],[6,b,12321848579059613695,c,a,f,d,e],[6,b,12370169555311111083,c,a,f,d,e],[6,b,12587190073825341102,c,a,f,d,e],[6,b,12610271374108307200,12659530246663417775,c,a,d,e],[6,b,12610271374108307200,c,a,f,d,e],[6,b,12610271374108307200,c,a,d,e],[6,b,12614493563184459535,c,a,f,d,e],[6,b,12658122850304700330,c,a,f,d,e],[6,b,12659337080509235200,c,a,f,d,e],[6,b,12659353637608165135,c,a,f,d,e],[6,b,12659524727630441130,c,a,f,d,e],[6,b,12659530243715891200,c,a,f,d,e],[6,b,12659530243968536335,c,a,f,d,e],[6,b,12659530246579202730,c,a,f,d,e],[6,b,12659530246663417775,c,a,f,d,e],[6,b,12659530246663417775,c,a,g,d,e],[6,b,12659530248010858495,c,a,f,d,e],[6,b,12659618551191044095,c,a,f,d,e],[6,b,12682048588402896895,c,a,f,d,e],[6,b,12731870419501494448,c,a,f,d,e],[6,b,12948890938015724467,c,a,f,d,e],[6,b,13455272147882261178,c,a,f,d,e],[6,b,13474975696904305408,c,a,f,d,e],[6,b,13489331139763223347,c,a,f,d,e],[6,b,13522827173100698538,c,a,f,d,e],[6,b,13527405908887011328,c,a,f,d,e],[6,b,13527462203023373107,c,a,f,d,e],[6,b,13527593556008217258,c,a,f,d,e],[6,b,13527612317570695168,c,a,f,d,e],[6,b,13527612318429688627,c,a,f,d,e],[6,b,13527612318429688627,a,f,d,e]]
def K_98 : List ℕ := [6,b,13527612320434006698,c,a,f,d,e]
def S_98 : List (List ℕ) := [[6,b,13527612320720337851,c,a,f,d,e],[6,b,13527612320720337851,c,a,g,d,e],[6,b,13527612321865662463,c,a,f,d,e],[6,b,13527687379568820223,c,a,f,d,e],[6,b,13546752911198895103,c,a,f,d,e],[6,b,13816973012072644543,c,a,f,d,e],[6,b,13835058058503389184,c,a,f,d,e],[6,b,13835269161514696704,c,a,f,d,e],[6,b,13835269164735971328,c,a,f,d,e],[6,b,13835269164735971328,c,a,a7,d,e],[6,b,13835269164735971328,c,a,g,d,e],[6,b,13871298511519137920,c,a,f,d,e],[6,b,13889101250810609664,c,a,f,d,e],[6,b,13889101254044418048,c,a,f,d,e],[6,b,13889101254044418048,c,a,f,d,18446744072648392704],[6,b,13889101254044418048,c,a,f,d,U],[6,b,13889101254044418048,c,a,f,d,y],[6,b,13889101254044418048,c,a,18429010054955990784,d,e],[6,b,13889101254044418048,c,a,a7,d,e],[6,b,13889101254044418048,c,a,a5,d,e],[6,b,13889101254044418048,c,a,g,d,e],[6,b,13889242541288620160,c,a,f,d,e],[6,b,13889312360277000192,c,a,f,d,e],[6,b,i2,c,a,f,d,e],[6,b,i2,c,a,f,d,18446744072648442048],[6,b,i2,c,a,f,d,q],[6,b,i2,c,a,f,h6,e],[6,b,i2,c,a,f,x,e],[6,b,i2,c,a,18429010879577128704,d,e],[6,b,i2,c,a,a7,d,e],[6,b,i2,c,a,a4,d,e],[6,b,i2,c,a,g,d,e],[6,b,13889313183832768640,c,a,f,d,e],[6,b,13889313184898138112,c,a,f,d,e],[6,b,13889313184910671872,c,a,f,d,e],[6,b,L,J,a,H,d,e],[6,b,L,J,a,f,d,e],[6,b,L,J,a,a7,d,e],[6,b,L,J,a,g,d,e],[6,b,L,J,d9,f,d,e],[6,b,L,14738254668489084040,a,f,d,e],[6,b,L,h,a,f,d,e],[6,b,L,h,a,a7,d,e],[6,b,L,h,a,g,d,e],[6,b,L,f3,a,f,d,e],[6,b,L,14757394382794312704,a,f,d,e],[6,b,L,14757395258954271744,a,f,d,e],[6,b,L,c,D,f,d,e]]
def K_99 : List ℕ := [6,b,L,c,16927600440168677376,a,f,d]
def S_99 : List (List ℕ) := [[6,b,L,c,a2,a,d,e],[6,b,L,c,E,a,f,e],[6,b,L,c,F,a,f,d],[6,b,L,c,17339123139398922400,f,d,e],[6,b,L,c,C,g,d,e],[6,b,L,c,17361553176610775200,f,d,e],[6,b,L,c,b7,f,d,e],[6,b,L,c,b5,f,d,e],[6,b,L,c,a,W,f,d],[6,b,L,c,a,X,f,e],[6,b,L,c,a,M,d,e],[6,b,L,c,a,N,d,e],[6,b,L,c,a,f,j,e],[6,b,L,c,a,f,k,d],[6,b,L,c,a,f,d,e],[6,b,L,c,a,f,d,18446744071570489472],[6,b,L,c,a,f,d,Y],[6,b,L,c,a,f,d,18446744072648392704],[6,b,L,c,a,f,d,U],[6,b,L,c,a,f,d,y],[6,b,L,c,a,f,18446603890271944832,e],[6,b,L,c,a,f,Z,e],[6,b,L,c,a,f,V,e],[6,b,L,c,a,f,h6,e],[6,b,L,c,a,f,x,e],[6,b,L,c,a,18410996206198128512,d,e],[6,b,L,c,a,a6,d,e],[6,b,L,c,a,18429010054955990784,d,e],[6,b,L,c,a,18429010879577128704,d,e],[6,b,L,c,a,a7,d,e],[6,b,L,c,a,j,g,e],[6,b,L,c,a,a5,d,e],[6,b,L,c,a,k,g,d],[6,b,L,c,a,a4,d,e],[6,b,L,c,a,g,d,e],[6,b,L,c,17723342345328784885,f,d,e],[6,b,L,c,d9,f,d,e],[6,b,L,c,a1,g,d,e],[6,b,L,c,f,f6,d,e],[6,b,L,c,g,d,e,Q],[6,b,L,14771750701826559231,a,f,d,e],[6,b,L,n,a,f,d,e],[6,b,13889313185112837324,c,a,f,d,e],[6,b,13889313185719185648,c,a,f,d,e],[6,b,13889313185971830783,c,a,f,d,e],[6,b,13889326430589865164,c,a,f,d,e],[6,b,13889366167627297008,c,a,f,d,e],[6,b,13889382724726226943,c,a,f,d,e]]
def K_100 : List ℕ := [6,b,13892690936171643084,c,a,f,d,e]
def S_100 : List (List ℕ) := [[6,b,13902824189954408688,c,a,f,d,e],[6,b,13907046379030561023,c,a,f,d,e],[6,b,13907046379030561023,c,a,d,e],[6,b,14178673876263027908,c,a,f,d,e],[6,b,14411738713266636800,c,a,f,d,e],[6,b,14450019894223751304,c,a,f,d,e],[6,b,14465782733441386688,c,a,f,d,e],[6,b,14467813806296268800,c,a,f,d,e],[6,b,14467963923993233544,c,a,f,d,e],[6,b,14468025737162571968,c,a,f,d,e],[6,b,14468034564246732800,c,a,W,f,d],[6,b,14468034564246732800,c,a,f,d,e],[6,b,14468034566537382024,c,a,f,d,e],[6,b,14468034567480590528,c,a,f,d,e],[6,b,14468034567615334600,J,a,f,d,e],[6,b,14468034567615334600,A,a,f,d,e],[6,b,14468034567615334600,c,a,W,f,d],[6,b,14468034567615334600,c,a,f,d,e],[6,b,14468034567615334600,c,a,g,d,e],[6,b,14699749183737298944,c,a,f,d,e],[6,b,i0,c,C,a,f,e],[6,b,i0,c,a,f,d,e],[6,b,i0,c,a,f,d,18446744072837136384],[6,b,i0,c,a,f,d,U],[6,b,i0,c,a,f,e,l],[6,b,i0,c,a,g,d,e],[6,b,i0,c,c3,f,d,e],[6,b,14699898720741263360,c,a,M,d,e],[6,b,14699898720741263360,c,a,f,d,e],[6,b,14699960293392433152,c,a,f,d,e],[6,b,14699973484109365248,c,a,f,d,e],[6,b,14699973484109365248,c,a,g,d,e],[6,b,14699973486391101440,c,a,f,d,e],[6,b,14699973487330639872,c,a,f,d,e],[6,b,14699973487531917312,c,a,f,d,e],[6,b,J,h,a,f,d,e],[6,b,J,h,a,g,d,e],[6,b,J,14757382013288497344,a,f,d,e],[6,b,J,14757395258765525184,a,f,d,e],[6,b,J,c,D,f,d,e],[6,b,J,c,a2,a,d,e],[6,b,J,c,E,a,f,e],[6,b,J,c,F,a,f,d],[6,b,J,c,B,a,H,d],[6,b,J,c,a,18014673391583296000,d,e],[6,b,J,c,a,e0,d,e]]
def K_101 : List ℕ := [6,b,J,c,a,W,f,d]
def S_101 : List (List ℕ) := [[6,b,J,c,a,h5,f,e],[6,b,J,c,a,X,f,e],[6,b,J,c,a,M,d,e],[6,b,J,c,a,H,d,e],[6,b,J,c,a,H,d,l],[6,b,J,c,a,18374966857988876800,d,e],[6,b,J,c,a,N,d,e],[6,b,J,c,a,18374966859163299840,d,e],[6,b,J,c,a,18374966859414896640,d,e],[6,b,J,c,a,f,j,e],[6,b,J,c,a,f,k,d],[6,b,J,c,a,f,d,e],[6,b,J,c,a,f,d,18446744071696320512],[6,b,J,c,a,f,d,Y],[6,b,J,c,a,f,d,18446744072837136384],[6,b,J,c,a,f,d,U],[6,b,J,c,a,f,d,y],[6,b,J,c,a,f,18446612136609155072,e],[6,b,J,c,a,f,Z,e],[6,b,J,c,a,f,V,e],[6,b,J,c,a,f,x,e],[6,b,J,c,a,18374966859431673855,d,e],[6,b,J,c,a,18398892597513158485,d,e],[6,b,J,c,a,a6,d,e],[6,b,J,c,a,a7,d,e],[6,b,J,c,a,j,g,e],[6,b,J,c,a,a5,d,e],[6,b,J,c,a,k,g,d],[6,b,J,c,a,k,d],[6,b,J,c,a,k,d,e],[6,b,J,c,a,f6,d,e],[6,b,J,c,a,a4,d,e],[6,b,J,c,a,g,d,e],[6,b,J,c,g1,f,d,e],[6,b,J,c,c3,f,d,e],[6,b,J,14974415777481871311,a,f,d,e],[6,b,J,17216923606038006988,a,f,d,e],[6,b,J,n,a,f,d,e],[6,b,14699973487545339084,c,a,f,d,e],[6,b,14699973488387620608,c,a,f,d,e],[6,b,14699973488404332543,c,a,f,d,e],[6,b,14699974363705298124,c,a,f,d,e],[6,b,14700029562624999168,c,a,f,d,e],[6,b,14700030657841659903,c,a,f,d,e],[6,b,14703351238792891404,c,a,f,d,e],[6,b,14719114078010526788,c,a,f,d,e]]
def K_102 : List ℕ := [6,b,14736002834315136128,c,a,f,d,e]
def S_102 : List (List ℕ) := [[6,b,14736002834315136128,c,a,a6,d,e],[6,b,14738029784001413120,c,a,f,d,e],[6,b,14738179901698377864,c,a,f,d,e],[6,b,14738254084373531648,c,a,f,d,e],[6,b,14738254665057566720,c,a,f,d,e],[6,b,14738254667348215944,c,a,f,d,e],[6,b,14738254668480171008,c,a,f,d,e],[6,b,14738254668489084040,c,a,f,d,e],[6,b,14738254668489084040,c,a,g,d,e],[6,b,14738254668489084040,w,a,f,d,e],[6,b,14753792382700879872,h,a,f,d,e],[6,b,14753792382700879872,h,a,g,d,e],[6,b,14753792382700879872,c,a,f,j,e],[6,b,14753792382700879872,c,a,f,d,e],[6,b,14753792382700879872,c,a,j,g,e],[6,b,14753792382700879872,c,a,g,d,e],[6,b,14754004313567183040,c,a,f,d,e],[6,b,14754016683072998400,c,a,f,d,e],[6,b,14754016683072998400,c,a,a5,d,e],[6,b,14754017504271532032,h,a,f,d,e],[6,b,14754017504271532032,h,a,g,d,e],[6,b,14754017504271532032,c,a,f,k,d],[6,b,14754017504271532032,c,a,f,d,e],[6,b,14754017504271532032,c,a,k,g,d],[6,b,14754017504271532032,c,a,g,d,e],[6,b,14754017507505389760,c,a,f,d,e],[6,b,14754017507694136320,c,a,f,d,e],[6,b,14754017507694136320,c,a,a4,d,e],[6,b,h,h,a,f,d,e],[6,b,h,h,a,g,d,e],[6,b,h,A,a,f,d,e],[6,b,h,A,a,g,d,e],[6,b,h,P,a,f,d,e],[6,b,h,P,a,g,d,e],[6,b,h,c,a,H,d,e],[6,b,h,c,a,f,j,e],[6,b,h,c,a,f,k,d],[6,b,h,c,a,f,d,e],[6,b,h,c,a,a7,d,e],[6,b,h,c,a,j,g,e],[6,b,h,c,a,k,g,d],[6,b,h,c,a,k,d],[6,b,h,c,a,k,d,e],[6,b,h,c,a,g,d,e],[6,b,h,17215835218375274218,a,f,d,e],[6,b,h,17215835218375274218,a,g,d,e]]
def K_103 : List ℕ := [6,b,h,w,a,f,d,e]
def S_103 : List (List ℕ) := [[6,b,h,w,a,g,d,e],[6,b,h,b4,a,f,d,e],[6,b,h,b4,a,g,d,e],[6,b,h,C,a,f,d,e],[6,b,h,C,a,g,d,e],[6,b,h,B,a,f,d,e],[6,b,h,B,a,g,d,e],[6,b,h,a,a,f,d,e],[6,b,h,a,a,g,d,e],[6,b,h,a,a0,f,d,e],[6,b,h,a,a0,g,d,e],[6,b,h,a,d9,f,d,e],[6,b,h,a,d9,g,d,e],[6,b,h,a,a1,f,d,e],[6,b,h,a,a1,g,d,e],[6,b,h,a,G,f,d,e],[6,b,h,a,G,g,d,e],[6,b,h,a,H,f,d,e],[6,b,h,a,H,g,d,e],[6,b,h,a,H,d,e],[6,b,h,a,f,f,d,e],[6,b,h,a,f,a8,d,e],[6,b,h,a,f,a7,d,e],[6,b,h,a,f,a9,d,e],[6,b,h,a,f,j,g,e],[6,b,h,a,f,j,d,e],[6,b,h,a,f,j,e],[6,b,h,a,f,k,g,d],[6,b,h,a,f,k,d],[6,b,h,a,f,k,d,e],[6,b,h,a,f,g,d,e],[6,b,h,a,f,d0,d,e],[6,b,h,a,f,d1,d,e],[6,b,h,a,f,b1,d,e],[6,b,h,a,f,d,d,e],[6,b,h,a,f,d,p,e],[6,b,h,a,f,d,18446687728033582272,e],[6,b,h,a,f,d,T,e],[6,b,h,a,f,d,R,e],[6,b,h,a,f,d,b2,e],[6,b,h,a,f,d,e2,e],[6,b,h,a,f,d,e]]
def K_104 : List ℕ := [6,b,h,a,f,d,e,e]
def S_104 : List (List ℕ) := [[6,b,h,a,f,d,e,S],[6,b,h,a,f,d,e,18446744072849771712],[6,b,h,a,f,d,e,q],[6,b,h,a,f,d,e,Q],[6,b,h,a,f,d,e,b3],[6,b,h,a,f,d,e,e3],[6,b,h,a,f,d,e,l],[6,b,h,a,a8,g,d,e],[6,b,h,a,a7,g,d,e],[6,b,h,a,a7,d,e],[6,b,h,a,a9,g,d,e],[6,b,h,a,j,g,d,e],[6,b,h,a,j,g,e],[6,b,h,a,k,g,d],[6,b,h,a,k,g,d,e],[6,b,h,a,k,d],[6,b,h,a,k,d,e],[6,b,h,a,g,g,d,e],[6,b,h,a,g,d0,d,e],[6,b,h,a,g,d1,d,e],[6,b,h,a,g,b1,d,e],[6,b,h,a,g,d,d,e],[6,b,h,a,g,d,p,e],[6,b,h,a,g,d,18446687728033582272,e],[6,b,h,a,g,d,T,e],[6,b,h,a,g,d,R,e],[6,b,h,a,g,d,b2,e],[6,b,h,a,g,d,e2,e],[6,b,h,a,g,d,e],[6,b,h,a,g,d,e,e],[6,b,h,a,g,d,e,S],[6,b,h,a,g,d,e,18446744072849771712],[6,b,h,a,g,d,e,q],[6,b,h,a,g,d,e,Q],[6,b,h,a,g,d,e,b3],[6,b,h,a,g,d,e,e3],[6,b,h,a,g,d,e,l],[6,b,d4,c,a,f,d,e],[6,b,d4,c,a,g,d,e]]
def K_105 : List ℕ := [6,b,d4,a,a0,f,d,e]
def S_105 : List (List ℕ) := [[6,b,d4,a,f,a8,d,e],[6,b,d4,a,f,g,d,e],[6,b,d4,a,f,d0,d,e],[6,b,d4,a,f,d,e],[6,b,d4,a,g,d0,d,e],[6,b,d4,a,g,d,e],[6,b,14757170078986272768,c,a,f,d,e],[6,b,14757170078986272768,c,a,f,d,U],[6,b,14757170078986272768,c,a,g,d,e],[6,b,14757170081276887040,c,a,f,d,e],[6,b,14757170082220081152,c,a,f,d,e],[6,b,14757170082408824832,c,a,f,d,e],[6,b,A,P,a,f,d,q],[6,b,A,14757395257822316680,a,f,d,e],[6,b,A,c,D,f,d,e],[6,b,A,c,d7,a,d,e],[6,b,A,c,a2,a,d,e],[6,b,A,c,E,a,f,e],[6,b,A,c,17216923606038006988,a,f,e],[6,b,A,c,F,a,f,d],[6,b,A,c,C,a,f,e],[6,b,A,c,C,a,f,U],[6,b,A,c,C,a,f,y],[6,b,A,c,C,a,a5,e],[6,b,A,c,C,a,g,e],[6,b,A,c,b8,a,f,e],[6,b,A,c,b5,a,f,e],[6,b,A,c,a,18084767257870336000,f,e],[6,b,A,c,a,W,f,d],[6,b,A,c,a,X,f,e],[6,b,A,c,a,18229670572478745804,f,e],[6,b,A,c,a,M,d,e],[6,b,A,c,a,H,f,l],[6,b,A,c,a,N,d,e],[6,b,A,c,a,f,18422537230001766400,e],[6,b,A,c,a,f,j,e],[6,b,A,c,a,f,k,d],[6,b,A,c,a,f,18446462601596108800,e],[6,b,A,c,a,f,18446462602775101440,e],[6,b,A,c,a,f,d,e],[6,b,A,c,a,f,d,18446744071705198592],[6,b,A,c,a,f,d,Y],[6,b,A,c,a,f,d,18446744072648392704],[6,b,A,c,a,f,d,18446744072837136384],[6,b,A,c,a,f,d,U]]
def K_106 : List ℕ := [6,b,A,c,a,f,d,y]
def S_106 : List (List ℕ) := [[6,b,A,c,a,f,18446479160126672655,e],[6,b,A,c,a,f,18446556426588345685,e],[6,b,A,c,a,f,Z,e],[6,b,A,c,a,f,V,e],[6,b,A,c,a,f,18446674533894045888,e],[6,b,A,c,a,f,18446686903399861248,e],[6,b,A,c,a,f,18446687779573137408,e],[6,b,A,c,a,f,T,e],[6,b,A,c,a,f,T,U],[6,b,A,c,a,f,x,e],[6,b,A,c,a,f,18446742978492825600,e],[6,b,A,c,a,f,e,18446744072277852160],[6,b,A,c,a,f,e,y],[6,b,A,c,a,f,e,l],[6,b,A,c,a,f,e,18446744073709538508],[6,b,A,c,a,f,U,l],[6,b,A,c,a,f,q,l],[6,b,A,c,a,f,y],[6,b,A,c,a,f,Q,l],[6,b,A,c,a,a6,d,e],[6,b,A,c,a,18429010054955990784,d,e],[6,b,A,c,a,a7,d,e],[6,b,A,c,a,j,g,e],[6,b,A,c,a,a5,d,e],[6,b,A,c,a,k,g,d],[6,b,A,c,a,a4,d,e],[6,b,A,c,a,g,d,e],[6,b,A,c,a,g,d,U],[6,b,A,c,a,g,T,e],[6,b,A,c,a,g,e,l],[6,b,A,c,c3,f,d,e],[6,b,A,c,e7,g,d,e],[6,b,A,n,a,f,d,e],[6,b,14757170082422246604,c,a,f,d,e],[6,b,14757170083281174528,c,14757395259826634751,a,f,e],[6,b,14757170083281174528,c,a,f,d,e],[6,b,14757170083281174528,c,a,f,e],[6,b,14757170083281240063,c,a,f,d],[6,b,14757170083281240063,c,a,f,d,e],[6,b,14757170958595522764,c,a,f,d,e],[6,b,14757183328101338124,c,a,f,d,e],[6,b,14757245141270676548,c,a,f,d,e],[6,b,14757311369666396288,c,a,f,d,e]]
def K_107 : List ℕ := [6,b,14757319616003606528,c,a,f,d,e]
def S_107 : List (List ℕ) := [[6,b,14757320196683202560,c,a,f,d,e],[6,b,14757320198973851784,c,a,f,d,e],[6,b,14757320200119123968,c,a,f,d,e],[6,b,14757320200119123968,c,a,f,V,e],[6,b,f3,P,a,f,d,e],[6,b,f3,c,C,a,f,e],[6,b,f3,c,a,M,d,e],[6,b,f3,c,a,f,d,e],[6,b,f3,c,a,f,d,18446744072850540680],[6,b,f3,c,a,f,Z,e],[6,b,f3,c,a,f,T,e],[6,b,f3,c,a,f,e,l],[6,b,f3,c,a,g,d,e],[6,b,f3,w,a,f,d,e],[6,b,14757381188654776320,c,a,f,d,e],[6,b,14757382009852526592,c,a,f,d,e],[6,b,14757382013086384320,c,a,f,d,e],[6,b,14757382013288448000,c,a,f,d,e],[6,b,14757382013288448000,c,a,f,x,e],[6,b,14757382013288497344,c,a,f,d,e],[6,b,14757382013288497344,c,a,f,e,l],[6,b,14757382013288497344,c,a,g,d,e],[6,b,14757382013288497344,a,f,d,e,q],[6,b,14757390843741259976,c,a,f,d,e],[6,b,14757390843741259976,a,a0,f,d,e],[6,b,14757390843741259976,a,f,d,p,e],[6,b,14757390843741259976,a,f,d,R,e],[6,b,14757390843741259976,a,f,d,18446738554676574970,e],[6,b,14757390843741259976,a,f,d,e],[6,b,14757394379358339072,c,a,f,d,e],[6,b,14757394382780943360,c,a,f,d,e],[6,b,14757394382794260480,c,a,f,d,e],[6,b,14757394382794312704,c,a,f,d,e],[6,b,14757394382794312704,c,a,g,d,e],[6,b,14757394966909865096,c,a,f,d,e],[6,b,e8,c,a,f,d,e],[6,b,e8,c,a,g,d,e],[6,b,e8,a,f,g,d,e],[6,b,e8,a,f,d,R,e],[6,b,e8,a,f,d,b2,e],[6,b,e8,a,f,d,e2,e],[6,b,e8,a,f,d,e],[6,b,e8,a,g,d,e2,e],[6,b,e8,a,g,d,e]]
def K_108 : List ℕ := [6,b,P,c,D,f,d,e]
def S_108 : List (List ℕ) := [[6,b,P,c,a2,a,d,e],[6,b,P,c,E,a,f,e],[6,b,P,c,F,a,f,d],[6,b,P,c,n,a,f,d],[6,b,P,c,a,W,f,d],[6,b,P,c,a,X,f,e],[6,b,P,c,a,M,d,e],[6,b,P,c,a,N,d,e],[6,b,P,c,a,N,d,q],[6,b,P,c,a,f,18422818331321958400,d],[6,b,P,c,a,f,j,e],[6,b,P,c,a,f,k,d],[6,b,P,c,a,f,d,i3],[6,b,P,c,a,f,d,e],[6,b,P,c,a,f,d,18446744070846240085],[6,b,P,c,a,f,d,Y],[6,b,P,c,a,f,d,18446744072648442048],[6,b,P,c,a,f,d,18446744072837188608],[6,b,P,c,a,f,d,U],[6,b,P,c,a,f,d,q],[6,b,P,c,a,f,d,y],[6,b,P,c,a,f,18446612720724672512,e],[6,b,P,c,a,f,Z,e],[6,b,P,c,a,f,V,e],[6,b,P,c,a,f,h6,e],[6,b,P,c,a,f,x,e],[6,b,P,c,a,a6,d,e],[6,b,P,c,a,18429010879577128704,d,e],[6,b,P,c,a,a7,d,e],[6,b,P,c,a,j,g,e],[6,b,P,c,a,a5,d,e],[6,b,P,c,a,k,g,d],[6,b,P,c,a,a4,d,e],[6,b,P,c,a,g,d,e],[6,b,P,c,a,g,d,q],[6,b,P,n,a,f,d],[6,b,P,n,a,f,d,e],[6,b,P,w,a,f,d,q],[6,b,14757395255531719884,c,a,f,d,e],[6,b,14757395255545037004,c,a,f,d,e],[6,b,14757395255733783564,c,a,f,d,e],[6,b,14757395256676992068,c,a,f,d,e],[6,b,14757395257687572608,c,a,f,d,e],[6,b,14757395257813403648,c,a,f,d,e],[6,b,14757395257822281728,c,a,f,d,e],[6,b,14757395257822316680,c,a,f,d,e]]
def K_109 : List ℕ := [6,b,14757395257822316680,c,a,f,d,Y]
def S_109 : List (List ℕ) := [[6,b,14757395257822316680,c,a,f,d,q],[6,b,14757395257822316680,c,a,g,d,e],[6,b,14757395258752942080,c,a,f,d,e],[6,b,14757395258765475840,c,a,f,d,e],[6,b,14757395258765475840,c,a,f,d,y],[6,b,14757395258765525184,c,a,f,d,e],[6,b,14757395258765525184,c,a,g,d,e],[6,b,14757395258900269256,c,a,f,d,e],[6,b,14757395258954219520,c,a,f,d,e],[6,b,14757395258954271744,c,a,f,d,e],[6,b,14757395258954271744,c,a,g,d,e],[6,b,14757395258963184776,c,a,f,d,e],[6,b,e9,c,a,f,d,e],[6,b,e9,c,a,g,d,e],[6,b,e9,a,f,g,d,e],[6,b,e9,a,f,d,e],[6,b,e9,a,f,d,e,Q],[6,b,e9,a,f,d,e,b3],[6,b,e9,a,f,d,e,e3],[6,b,e9,a,g,d,e],[6,b,e9,a,g,d,e,e3],[6,b,g7,c,a,f,d,e],[6,b,g7,c,a,f,d,U],[6,b,g7,c,a,f,d,q],[6,b,g7,c,a,g,d,e],[6,b,g7,a,f,d,e,q],[6,b,g7,a,f,d,q],[6,b,g7,a,f,d,q,l],[6,b,g4,c,a,f,d,e],[6,b,g4,a,f,d,p,e],[6,b,g4,a,f,d,e],[6,b,g4,a,f,d,e,S],[6,b,g4,a,f,d,e,l],[6,b,g4,a,f,d,e,18446744073709529770],[6,b,14757395258967638208,c,a,f,d,e],[6,b,14757395258967641088,c,a,f,d,e],[6,b,c,c,D,f,d,e],[6,b,c,c,a2,a,d,e],[6,b,c,c,E,a,f,e],[6,b,c,c,F,a,f,d],[6,b,c,c,a,W,f,d],[6,b,c,c,a,X,f,e]]
def K_110 : List ℕ := [6,b,c,c,a,M,d,e]
def S_110 : List (List ℕ) := [[6,b,c,c,a,N,d,e],[6,b,c,c,a,f,j,e],[6,b,c,c,a,f,k,d],[6,b,c,c,a,f,d,e],[6,b,c,c,a,f,d,Y],[6,b,c,c,a,f,d,U],[6,b,c,c,a,f,d,y],[6,b,c,c,a,f,Z,e],[6,b,c,c,a,f,V,e],[6,b,c,c,a,f,x,e],[6,b,c,c,a,a6,d,e],[6,b,c,c,a,a7,d,e],[6,b,c,c,a,j,g,e],[6,b,c,c,a,a5,d,e],[6,b,c,c,a,k,g,d],[6,b,c,c,a,a4,d,e],[6,b,c,c,a,g,d,e],[6,b,c,14757395258967654399,a,f,d,e],[6,b,c,14757395258970983679,a,f,d,e],[6,b,c,14757395259018170319,a,f,d,e],[6,b,c,14757395259253972445,a,f,d,e],[6,b,c,14757395259540303598,a,f,d,e],[6,b,c,14757395259776105724,a,f,d,e],[6,b,c,14757395259823292364,a,f,d,e],[6,b,c,14757395259826621644,a,f,d,e],[6,b,c,14757395259826634751,a,f,d,e],[6,b,c,14757395259826634751,a,g,d,e],[6,b,c,14757395478010973439,a,f,d,e],[6,b,c,14757398570387427279,a,f,d,e],[6,b,c,14757414023679761885,a,f,d,e],[6,b,c,14757432788391882478,a,f,d,e],[6,b,c,14757448241684217084,a,f,d,e],[6,b,c,14757451334060670924,a,f,d,e],[6,b,c,14757451549668016128,a,f,d,e],[6,b,c,14757451549668081663,a,f,d,e],[6,b,c,14757451553103989964,a,f,d,e],[6,b,c,14757451553104003071,a,f,d,e],[6,b,c,14757451553104003071,a,g,d,e],[6,b,c,14757451553962983423,a,f,d,e],[6,b,c,d5,a,f,d,e],[6,b,c,d5,a,g,d,e],[6,b,c,14762180406587280605,a,f,d,e],[6,b,c,14766965554206919918,a,f,d,e],[6,b,c,14770906264011328764,a,f,d,e],[6,b,c,14771525306237779968,a,f,d,e],[6,b,c,14771526401454440703,a,f,d,e],[6,b,c,14771750482783227084,a,f,d,e],[6,b,c,14771750698387243008,a,f,d,e]]
def K_111 : List ℕ := [6,b,c,14771750698403954943,a,f,d,e]
def S_111 : List (List ℕ) := [[6,b,c,14771750701823216844,a,f,d,e],[6,b,c,14771750701826559231,a,f,d,e],[6,b,c,14771750701826559231,a,g,d,e],[6,b,c,14771750702682210303,a,f,d,e],[6,b,c,14771806776919588863,a,f,d,e],[6,b,c,14829735431805717965,a,f,d,e],[6,b,c,14902075604643794638,a,f,d,e],[6,b,c,14916149568230969088,14974415777481871311,a,d,e],[6,b,c,14916149568230969088,a,f,d,e],[6,b,c,14916149568230969088,a,d,e],[6,b,c,14920371757307121423,a,f,d,e],[6,b,c,14973571339666640844,a,f,d,e],[6,b,c,14974187289516638208,a,f,d,e],[6,b,c,14974203846615568143,a,f,d,e],[6,b,c,14974412466062085324,a,f,d,e],[6,b,c,14974415773995368448,a,f,d,e],[6,b,c,14974415774248013583,a,f,d,e],[6,b,c,14974415777431342284,a,f,d,e],[6,b,c,14974415777481871311,a,f,d,e],[6,b,c,14974415777481871311,a,g,d,e],[6,b,c,14974415778290335743,a,f,d,e],[6,b,c,14974468760198447103,a,f,d,e],[6,b,c,14987926782525558783,a,f,d,e],[6,b,c,15046755950319947984,a,f,d,e],[6,b,c,15408456814510331349,a,f,d,e],[6,b,c,15914838024376868060,a,f,d,e],[6,b,c,15924971278159633664,a,f,d,e],[6,b,c,15948897016257830229,a,f,d,e],[6,b,c,15982393049595305420,a,f,d,e],[6,b,c,15986934255957377024,a,f,d,e],[6,b,c,15987028079517979989,a,f,d,e],[6,b,c,15987159432502824140,a,f,d,e],[6,b,c,15987178193492639744,a,f,d,e],[6,b,c,15987178194924295509,a,f,d,e],[6,b,c,15987178196928613580,a,f,d,e],[6,b,c,15987178197214944733,a,f,d,e],[6,b,c,15987178197214944733,a,g,d,e],[6,b,c,15987178197787607039,a,f,d,e],[6,b,c,15987215726639185919,a,f,d,e],[6,b,c,15996748492454223359,a,f,d,e],[6,b,c,16131858542891098079,a,f,d,e],[6,b,c,16141147358858633216,D,f,d,e],[6,b,c,16141147358858633216,a2,a,d,e],[6,b,c,16141147358858633216,a,f,d,e],[6,b,c,16186184042337591456,a,f,d,e],[6,b,c,16195191379033383104,a,f,d,e]]
def K_112 : List ℕ := [6,b,c,16203951463051821056,D,f,d,e]
def S_112 : List (List ℕ) := [[6,b,c,16203951463051821056,E,a,f,e],[6,b,c,16203951463051821056,a,f,d,e],[6,b,c,16204128072107073696,a,f,d,e],[6,b,c,16204163393918124224,a,f,d,e],[6,b,c,16204198711956340736,D,f,d,e],[6,b,c,16204198711956340736,F,a,f,d],[6,b,c,16204198711956340736,a,f,d,e],[6,b,c,16204198714651222176,a,f,d,e],[6,b,c,16204198715190198464,a,f,d,e],[6,b,c,D,D,f,d,e],[6,b,c,D,16927600444109941482,f,d,e],[6,b,c,D,17072280789786094828,f,d,e],[6,b,c,D,a2,w,d,e],[6,b,c,D,a2,a,d,e],[6,b,c,D,a2,f,d,e],[6,b,c,D,a2,d,e],[6,b,c,D,E,w,f,e],[6,b,c,D,E,a,f,e],[6,b,c,D,E,f,d,e],[6,b,c,D,E,f,e],[6,b,c,D,F,w,f,d],[6,b,c,D,F,a,f,d],[6,b,c,D,F,f,d],[6,b,c,D,F,f,d,e],[6,b,c,D,w,f,d,e],[6,b,c,D,w,f4,d,e],[6,b,c,D,w,g,d,e],[6,b,c,D,b4,f,d,e],[6,b,c,D,C,f,d,e],[6,b,c,D,B,f,d,e],[6,b,c,D,a,f,d,e],[6,b,c,D,a,f4,d,e],[6,b,c,D,a,g,d,e],[6,b,c,D,a0,f,d,e],[6,b,c,D,a1,f,d,e],[6,b,c,D,18374403900871474942,f,d,e],[6,b,c,D,G,f,d,e],[6,b,c,D,H,f,d,e],[6,b,c,D,f,f,d,e],[6,b,c,D,f,a8,d,e],[6,b,c,D,f,a9,d,e],[6,b,c,D,f,f4,d,e],[6,b,c,D,f,18441958926089912302,d,e]]
def K_113 : List ℕ := [6,b,c,D,f,g,d,e]
def S_113 : List (List ℕ) := [[6,b,c,D,f,b1,d,e],[6,b,c,D,f,d,d,e],[6,b,c,D,f,d,p,e],[6,b,c,D,f,d,T,e],[6,b,c,D,f,d,18446709855705096416,e],[6,b,c,D,f,d,18446725308997431022,e],[6,b,c,D,f,d,R,e],[6,b,c,D,f,d,b2,e],[6,b,c,D,f,d,e],[6,b,c,D,f,d,e,e],[6,b,c,D,f,d,e,S],[6,b,c,D,f,d,e,q],[6,b,c,D,f,d,e,18446744073187418336],[6,b,c,D,f,d,e,18446744073423220462],[6,b,c,D,f,d,e,Q],[6,b,c,D,f,d,e,b3],[6,b,c,D,f,d,e,l],[6,b,c,D,f4,d,e],[6,b,c,D,g,d,e],[6,b,c,16861734294521965056,a,f,d,e],[6,b,c,16909585770718358186,a,f,d,e],[6,b,c,16915778314696714944,a,f,d,e],[6,b,c,16927342153366634496,a,f,d,e],[6,b,c,i8,a,f,d,e],[6,b,c,16927554084232937664,a,f,d,e],[6,b,c,16927600440168677376,16927600444109941482,a,f,d],[6,b,c,16927600440168677376,a,f,d],[6,b,c,16927600440168677376,a,f,d,e],[6,b,c,f7,a,f,d,e],[6,b,c,16927600443402535104,a,f,d,e],[6,b,c,16927600444109941482,a,f,d,e],[6,b,c,16927600444109941482,a,a7,d,e],[6,b,c,16927600444109941482,a,g,d,e],[6,b,c,17005851681654631424,a,f,d,e],[6,b,c,17050888365133589664,a,f,d,e],[6,b,c,17063273453090303180,a,f,d,e],[6,b,c,17072020291429597184,17072280789786094828,a,f,e],[6,b,c,17072020291429597184,a,f,d,e],[6,b,c,17072020291429597184,a,f,e],[6,b,c,17072196900484849824,a,f,d,e],[6,b,c,f8,a,f,d,e]]
def K_114 : List ℕ := [6,b,c,17072280785811144704,a,f,d,e]
def S_114 : List (List ℕ) := [[6,b,c,17072280788506026144,a,f,d,e],[6,b,c,i7,a,f,d,e],[6,b,c,17072280789786094828,a,f,d,e],[6,b,c,17072280789786094828,a,a6,d,e],[6,b,c,17072280789786094828,a,g,d,e],[6,b,c,17149707385019826176,a2,a,d,e],[6,b,c,17149707385019826176,E,a,f,e],[6,b,c,17149707385019826176,a,f,d,e],[6,b,c,d7,o,a,d,e],[6,b,c,d7,a,f,d,e],[6,b,c,d7,a,d,e],[6,b,c,17149931685391944704,a,f,d,e],[6,b,c,17149969064794259456,a2,a,d,e],[6,b,c,17149969064794259456,F,a,f,d],[6,b,c,17149969064794259456,a,f,d,e],[6,b,c,17149969067646429696,a,f,d,e],[6,b,c,d8,n,a,d,e],[6,b,c,d8,a,f,d,e],[6,b,c,d8,a,d,e],[6,b,c,a2,a2,a,d,e],[6,b,c,a2,17197820544983690922,a,d,e],[6,b,c,a2,17207390840222969548,a,d,e],[6,b,c,a2,E,w,a,e],[6,b,c,a2,E,a,f,e],[6,b,c,a2,E,a,d,e],[6,b,c,a2,E,a,e],[6,b,c,a2,F,w,a,d],[6,b,c,a2,F,a,f,d],[6,b,c,a2,F,a,d],[6,b,c,a2,F,a,d,e],[6,b,c,a2,w,a,d,e],[6,b,c,a2,b4,a,d,e],[6,b,c,a2,C,a,d,e],[6,b,c,a2,B,a,d,e],[6,b,c,a2,a,a,d,e],[6,b,c,a2,a,a0,d,e],[6,b,c,a2,a,a1,d,e],[6,b,c,a2,a,18370463191067066096,d,e],[6,b,c,a2,a,18374403900871474942,d,e],[6,b,c,a2,a,G,d,e],[6,b,c,a2,a,H,d,e],[6,b,c,a2,a,f,d,e]]
def K_115 : List ℕ := [6,b,c,a2,a,a8,d,e]
def S_115 : List (List ℕ) := [[6,b,c,a2,a,a9,d,e],[6,b,c,a2,a,18441958926089912302,d,e],[6,b,c,a2,a,g,d,e],[6,b,c,a2,a,b1,d,e],[6,b,c,a2,a,d,d,e],[6,b,c,a2,a,d,p,e],[6,b,c,a2,a,d,T,e],[6,b,c,a2,a,d,18446724286795214336,e],[6,b,c,a2,a,d,18446725308997431022,e],[6,b,c,a2,a,d,R,e],[6,b,c,a2,a,d,b2,e],[6,b,c,a2,a,d,e],[6,b,c,a2,a,d,e,e],[6,b,c,a2,a,d,e,S],[6,b,c,a2,a,d,e,q],[6,b,c,a2,a,d,e,18446744073407622656],[6,b,c,a2,a,d,e,18446744073423220462],[6,b,c,a2,a,d,e,Q],[6,b,c,a2,a,d,e,b3],[6,b,c,a2,a,d,e,l],[6,b,c,17197558131071778816,a,f,d,e],[6,b,c,h0,a,f,d,e],[6,b,c,17197782431443897344,a,f,d,e],[6,b,c,17197820540979511296,a,f,d,e],[6,b,c,17197820543842822826,a,f,d,e],[6,b,c,17197820544402115584,a,f,d,e],[6,b,c,17197820544983690922,a,f,d,e],[6,b,c,17197820544983690922,a,g,d,e],[6,b,c,17207128280282169344,a,f,d,e],[6,b,c,17207315197258934784,a,f,d,e],[6,b,c,17207353456827616460,a,f,d,e],[6,b,c,17207390836216561664,a,f,d,e],[6,b,c,17207390839068731904,a,f,d,e],[6,b,c,g8,a,f,d,e],[6,b,c,17207390840222969548,a,f,d,e],[6,b,c,17207390840222969548,a,g,d,e],[6,b,c,h3,w,a,d,e],[6,b,c,h3,a,f,d,e],[6,b,c,h3,a,g,d,e],[6,b,c,h3,a,d,e],[6,b,c,17215835218375274218,a,f,d,e],[6,b,c,17215835218375274218,a,g,d,e],[6,b,c,17216398176918761196,a,f,d,e],[6,b,c,17216398176918761196,a,g,d,e],[6,b,c,17216698425483984896,E,a,f,e]]
def K_116 : List ℕ := [6,b,c,17216698425483984896,F,a,f,d]
def S_116 : List (List ℕ) := [[6,b,c,17216698425483984896,a,f,d,e],[6,b,c,17216698428347252736,a,f,d,e],[6,b,c,17216698428919906304,a,f,d,e],[6,b,c,E,E,a,f,e],[6,b,c,E,o,a,f,e],[6,b,c,E,17216923606038006988,a,f,e],[6,b,c,E,F,w,a,f],[6,b,c,E,F,a,f],[6,b,c,E,F,a,f,d],[6,b,c,E,F,a,f,e],[6,b,c,E,w,a,f,e],[6,b,c,E,w,a,g,e],[6,b,c,E,b4,a,f,e],[6,b,c,E,C,a,f,e],[6,b,c,E,B,a,f,e],[6,b,c,E,a,a,f,e],[6,b,c,E,a,a0,f,e],[6,b,c,E,a,a1,f,e],[6,b,c,E,a,18374388447579140336,f,e],[6,b,c,E,a,18374403900871474942,f,e],[6,b,c,E,a,G,f,e],[6,b,c,E,a,H,f,e],[6,b,c,E,a,f,f,e],[6,b,c,E,a,f,a8,e],[6,b,c,E,a,f,a9,e],[6,b,c,E,a,f,18441957903887695616,e],[6,b,c,E,a,f,18441958926089912302,e],[6,b,c,E,a,f,g,e],[6,b,c,E,a,f,b1,e],[6,b,c,E,a,f,d,e],[6,b,c,E,a,f,p,e],[6,b,c,E,a,f,T,e],[6,b,c,E,a,f,18446725308997431022,e],[6,b,c,E,a,f,R,e],[6,b,c,E,a,f,b2,e],[6,b,c,E,a,f,e],[6,b,c,E,a,f,e,e],[6,b,c,E,a,f,e,S],[6,b,c,E,a,f,e,q],[6,b,c,E,a,f,e,18446744073423159296],[6,b,c,E,a,f,e,18446744073423220462],[6,b,c,E,a,f,e,Q],[6,b,c,E,a,f,e,b3],[6,b,c,E,a,f,e,l],[6,b,c,E,a,g,d,e]]
def K_117 : List ℕ := [6,b,c,E,a,g,e]
def S_117 : List (List ℕ) := [[6,b,c,17216886072605147136,a,f,d,e],[6,b,c,17216886075468458666,a,f,d,e],[6,b,c,17216886076041068544,a,f,d,e],[6,b,c,o,C,a,f,e],[6,b,c,o,a,f,d,e],[6,b,c,o,a,f,d,U],[6,b,c,o,a,f,T,e],[6,b,c,o,a,f,e,l],[6,b,c,o,a,g,d,e],[6,b,c,17216923602029379584,a,f,d,e],[6,b,c,17216923604892647424,a,f,d,e],[6,b,c,17216923605465353420,a,f,d,e],[6,b,c,17216923606038006988,a,f,d,e],[6,b,c,17216923606038006988,a,f,p,e],[6,b,c,17216923606038006988,a,g,d,e],[6,b,c,17216945682169913568,a,f,d,e],[6,b,c,17216956720235866858,a,f,d,e],[6,b,c,17216958927849057516,a,f,d,e],[6,b,c,17216960113260031488,a,f,d,e],[6,b,c,17216960843404471978,a,f,d,e],[6,b,c,17216960989433360076,a,f,d,e],[6,b,c,F,F,a,f,d],[6,b,c,F,17216961134316923562,a,f,d],[6,b,c,F,n,a,f,d],[6,b,c,F,w,a,f,d],[6,b,c,F,w,a,g,d],[6,b,c,F,b4,a,f,d],[6,b,c,F,C,a,f,d],[6,b,c,F,B,a,f,d],[6,b,c,F,a,a,f,d],[6,b,c,F,a,a0,f,d],[6,b,c,F,a,a1,f,d],[6,b,c,F,a,18374403900635672816,f,d],[6,b,c,F,a,18374403900871474942,f,d],[6,b,c,F,a,G,f,d],[6,b,c,F,a,H,f,d],[6,b,c,F,a,f,f,d],[6,b,c,F,a,f,a8,d],[6,b,c,F,a,f,a9,d],[6,b,c,F,a,f,18441958926074314496,d],[6,b,c,F,a,f,18441958926089912302,d],[6,b,c,F,a,f,g,d],[6,b,c,F,a,f,b1,d],[6,b,c,F,a,f,d],[6,b,c,F,a,f,d,d],[6,b,c,F,a,f,d,p]]
def K_118 : List ℕ := [6,b,c,F,a,f,d,T]
def S_118 : List (List ℕ) := [[6,b,c,F,a,f,d,18446725308997369856],[6,b,c,F,a,f,d,18446725308997431022],[6,b,c,F,a,f,d,R],[6,b,c,F,a,f,d,b2],[6,b,c,F,a,f,d,e],[6,b,c,F,a,f,d,S],[6,b,c,F,a,f,d,q],[6,b,c,F,a,f,d,18446744073423220462],[6,b,c,F,a,f,d,Q],[6,b,c,F,a,f,d,b3],[6,b,c,F,a,f,d,l],[6,b,c,F,a,g,d],[6,b,c,F,a,g,d,e],[6,b,c,17216961134316923562,a,f,d,e],[6,b,c,17216961134316923562,a,f,d,q],[6,b,c,17216961134316923562,a,g,d,e],[6,b,c,n,B,a,f,d],[6,b,c,n,a,f,d,e],[6,b,c,n,a,f,d,S],[6,b,c,n,a,f,d,l],[6,b,c,n,a,f,V,e],[6,b,c,n,a,g,d,e],[6,b,c,17216961135226446048,a,f,d,e],[6,b,c,17216961135394876138,a,f,d,e],[6,b,c,17216961135428562156,a,f,d,e],[6,b,c,17216961135446650368,a,f,d,e],[6,b,c,17216961135457791658,a,f,d,e],[6,b,c,17216961135460019916,a,f,d,e],[6,b,c,17216961135462187008,a,f,d,e],[6,b,c,17216961135462230698,a,f,d,e],[6,b,c,17216961135462239436,a,f,d,e],[6,b,c,w,i6,f,d,e],[6,b,c,w,17361623820232876256,f,d,e],[6,b,c,w,17361641480868913376,f,d,e],[6,b,c,w,a,W,f,d],[6,b,c,w,a,X,f,e],[6,b,c,w,a,18302908165848628736,d,e],[6,b,c,w,a,18370463191067066096,d,e],[6,b,c,w,a,18374123533996261376,f,e],[6,b,c,w,a,18374403896593350656,f,d],[6,b,c,w,a,M,d,e],[6,b,c,w,a,18374948167717285376,d,e],[6,b,c,w,a,N,d,e],[6,b,c,w,a,18374966859129744896,d,e],[6,b,c,w,a,f,18441677528422547456,e],[6,b,c,w,a,f,18441958921796059136,d]]
def K_119 : List ℕ := [6,b,c,w,a,f,j,e]
def S_119 : List (List ℕ) := [[6,b,c,w,a,f,k,d],[6,b,c,w,a,f,i4,e],[6,b,c,w,a,f,d,i5],[6,b,c,w,a,f,d,e],[6,b,c,w,a,f,d,18446744069700915473],[6,b,c,w,a,f,d,Y],[6,b,c,w,a,f,d,U],[6,b,c,w,a,f,d,y],[6,b,c,w,a,f,18446481367739863313,e],[6,b,c,w,a,f,Z,e],[6,b,c,w,a,f,V,e],[6,b,c,w,a,f,x,e],[6,b,c,w,a,18379752007034601233,d,e],[6,b,c,w,a,a6,d,e],[6,b,c,w,a,a7,d,e],[6,b,c,w,a,f4,d,e],[6,b,c,w,a,j,g,e],[6,b,c,w,a,a5,d,e],[6,b,c,w,a,k,g,d],[6,b,c,w,a,a4,d,e],[6,b,c,w,a,g,d,e],[6,b,c,w,17433981653976478193,f,d,e],[6,b,c,17216961135748579327,a,f,d,e],[6,b,c,17216979900174368767,a,f,d,e],[6,b,c,17221746283081887487,a,f,d,e],[6,b,c,17289301308300324847,a,f,d,e],[6,b,c,17293822569102704640,a,f,d,e],[6,b,c,17293822573129236480,a,f,d,e],[6,b,c,17293822573129236480,a,f,d,18446744073441116160],[6,b,c,17293822573129236480,a,f,d,y],[6,b,c,17293822573129236480,a,a5,d,e],[6,b,c,17293822573129236480,a,g,d,e],[6,b,c,17293998494989721600,a,M,d,e],[6,b,c,17293998494989721600,a,f,d,e],[6,b,c,17294033679361818624,a,f,d,e],[6,b,c,17294086451893370880,a,f,d,e],[6,b,c,17294086451893370880,a,f,18446726485818408960,e],[6,b,c,17294086451893370880,a,f,x,e],[6,b,c,17294086451893370880,a,a4,d,e],[6,b,c,17294086451893370880,a,g,d,e],[6,b,c,17294086454577766400,a,f,d,e],[6,b,c,17294086455114645504,a,N,d,e],[6,b,c,17294086455114645504,a,f,d,e],[6,b,c,17294086455919902720,a,f,d,e],[6,b,c,b4,a,W,f,d],[6,b,c,b4,a,X,f,e],[6,b,c,b4,a,M,d,e],[6,b,c,b4,a,N,d,e]]
def K_120 : List ℕ := [6,b,c,b4,a,f,j,e]
def S_120 : List (List ℕ) := [[6,b,c,b4,a,f,k,d],[6,b,c,b4,a,f,d,e],[6,b,c,b4,a,f,d,Y],[6,b,c,b4,a,f,d,U],[6,b,c,b4,a,f,d,18446744073441116160],[6,b,c,b4,a,f,d,y],[6,b,c,b4,a,f,Z,e],[6,b,c,b4,a,f,V,e],[6,b,c,b4,a,f,18446726485818408960,e],[6,b,c,b4,a,f,x,e],[6,b,c,b4,a,a6,d,e],[6,b,c,b4,a,a7,d,e],[6,b,c,b4,a,j,g,e],[6,b,c,b4,a,a5,d,e],[6,b,c,b4,a,k,g,d],[6,b,c,b4,a,a4,d,e],[6,b,c,b4,a,g,d,e],[6,b,c,17294086455935693040,a,f,d,e],[6,b,c,17294086456171626240,a,f,d,e],[6,b,c,17294086456188338175,a,f,d,e],[6,b,c,17294087486712115440,a,f,d,e],[6,b,c,17294102948594384640,a,f,d,e],[6,b,c,17294104043811045375,a,f,d,e],[6,b,c,17307597460963651632,a,f,d,e],[6,b,c,17316604797659443280,a,f,d,e],[6,b,c,17330115802703130752,a,f,d,e],[6,b,c,17338858569413427200,a,f,d,e],[6,b,c,17339035178468679840,a,f,d,e],[6,b,c,17339122452204154880,a,f,d,e],[6,b,c,17339123135361843200,a,f,d,e],[6,b,c,17339123138056724640,a,f,d,e],[6,b,c,17339123139388436480,a,f,d,e],[6,b,c,17339123139398922400,a,f,d,e],[6,b,c,17339123139398922400,a,a6,d,e],[6,b,c,17339123139398922400,a,g,d,e],[6,b,c,17347865768670265344,a,f,d,e],[6,b,c,17348077699536568512,a,f,d,e],[6,b,c,17348129651460993024,a,f,d,e],[6,b,c,17348130472055537664,a,f,d,e],[6,b,c,17348130475289395392,a,f,d,e],[6,b,c,17348130476082130944,a,f,d,e],[6,b,c,17348130476094714048,a,f,d,e],[6,b,c,17348130476094714048,a,a7,d,e],[6,b,c,17348130476094714048,a,g,d,e],[6,b,c,i6,a,f,d,e],[6,b,c,i6,f,a8,d,e],[6,b,c,i6,f,a9,d,e],[6,b,c,i6,f,18441958926089912302,d,e]]
def K_121 : List ℕ := [6,b,c,i6,f,d,e]
def S_121 : List (List ℕ) := [[6,b,c,17361376563513262080,a,f,d,e],[6,b,c,17361376563513262080,a,f,d,y],[6,b,c,17361376563513262080,a,f,x,e],[6,b,c,17361376563513262080,a,18442520853825519360,d,e],[6,b,c,17361376563513262080,a,a5,d,e],[6,b,c,17361376563513262080,a,a4,d,e],[6,b,c,17361376563513262080,a,g,d,e],[6,b,c,17361376566208102400,a,f,d,e],[6,b,c,17361376566747070464,a,f,d,e],[6,b,c,17361376567539793920,a,f,d,e],[6,b,c,C,B,g,d,e],[6,b,c,C,b7,f,d,e],[6,b,c,C,17361641480329937088,f,d,e],[6,b,c,C,a,W,f,d],[6,b,c,C,a,X,f,e],[6,b,c,C,a,G,f,e],[6,b,c,C,a,G,f,y],[6,b,c,C,a,G,a5,e],[6,b,c,C,a,G,g,e],[6,b,c,C,a,M,f,e],[6,b,c,C,a,M,d,e],[6,b,c,C,a,M,p,e],[6,b,c,C,a,M,e],[6,b,c,C,a,N,d,e],[6,b,c,C,a,f,18422537230001766400,e],[6,b,c,C,a,f,18422724877122972330,e],[6,b,c,C,a,f,18432107379212156928,e],[6,b,c,C,a,f,j,e],[6,b,c,C,a,f,k,d],[6,b,c,C,a,f,i1,e],[6,b,c,C,a,f,18446462603011031040,e],[6,b,c,C,a,f,d,e],[6,b,c,C,a,f,d,Y],[6,b,c,C,a,f,d,h7],[6,b,c,C,a,f,d,18446744072648392704],[6,b,c,C,a,f,d,U],[6,b,c,C,a,f,d,18446744073441116160],[6,b,c,C,a,f,d,y],[6,b,c,C,a,f,18446463698244403455,e],[6,b,c,C,a,f,18446518897164104499,e],[6,b,c,C,a,f,Z,e],[6,b,c,C,a,f,18446639212082995360,e],[6,b,c,C,a,f,18446649520004508160,e],[6,b,c,C,a,f,V,e],[6,b,c,C,a,f,p,e],[6,b,c,C,a,f,p,y]]
def K_122 : List ℕ := [6,b,c,C,a,f,x,e]
def S_122 : List (List ℕ) := [[6,b,c,C,a,18420002855699152640,d,e],[6,b,c,C,a,a6,d,e],[6,b,c,C,a,18429010054955990784,d,e],[6,b,c,C,a,a7,d,e],[6,b,c,C,a,j,a5,e],[6,b,c,C,a,j,g,e],[6,b,c,C,a,18442520853825519360,d,e],[6,b,c,C,a,a5,d,e],[6,b,c,C,a,a5,d,y],[6,b,c,C,a,a5,p,e],[6,b,c,C,a,k,g,d],[6,b,c,C,a,a4,d,e],[6,b,c,C,a,g,d,e],[6,b,c,C,a,g,d,y],[6,b,c,C,a,g,p,e],[6,b,c,C,e0,f,d,e],[6,b,c,C,a0,g,d,e],[6,b,c,C,G,f,f5,e],[6,b,c,C,f,f5,d,e],[6,b,c,C,g,d,R,e],[6,b,c,17361376567555584240,a,f,d,e],[6,b,c,17361376567808163840,a,f,d,e],[6,b,c,17361376567808229375,a,f,d],[6,b,c,17361376567808229375,a,f,d,e],[6,b,c,17361377598347673840,a,f,d,e],[6,b,c,17361429550272098352,a,f,d,e],[6,b,c,17361464872083148880,a,f,d,e],[6,b,c,17361517854799724672,a,f,d,e],[6,b,c,17361517854799724672,a,f,Z,e],[6,b,c,17361552489416007680,a,f,d,e],[6,b,c,17361553172568473600,a,f,d,e],[6,b,c,17361553175263355040,a,f,d,e],[6,b,c,17361553176610734080,a,f,d,e],[6,b,c,17361553176610734080,a,f,V,e],[6,b,c,17361553176610775200,B,f,d,e],[6,b,c,17361553176610775200,a,M,d,e],[6,b,c,17361553176610775200,a,f,d,e],[6,b,c,17361553176610775200,a,18442521541036015520,d,e],[6,b,c,17361553176610775200,a,g,d,e],[6,b,c,17361587673788104704,a,f,d,e],[6,b,c,17361588494379515904,a,f,d,e],[6,b,c,17361588497613373632,a,f,d,e],[6,b,c,17361588498421776384,a,f,d,e],[6,b,c,b8,B,f,d,e],[6,b,c,b8,a,f,d,e],[6,b,c,b8,a,f,p,e]]
def K_123 : List ℕ := [6,b,c,b8,a,18442521678474969024,d,e]
def S_123 : List (List ℕ) := [[6,b,c,b8,a,g,d,e],[6,b,c,b8,f,g,d,e],[6,b,c,b8,g,d,T,e],[6,b,c,b8,g,d,e],[6,b,c,17361623820232876256,a,f,d,e],[6,b,c,17361623820232876256,f,d,p,e],[6,b,c,17361623820232876256,f,d,T,e],[6,b,c,17361623820232876256,f,d,18446725308997431022,e],[6,b,c,17361623820232876256,f,d,e],[6,b,c,17361640446303928320,a,f,d,e],[6,b,c,17361640450330521600,a,f,d,e],[6,b,c,17361640450346188800,a,f,d,e],[6,b,c,17361640450346250240,a,f,d,e],[6,b,c,17361640450346250240,a,a5,d,e],[6,b,c,17361640450346250240,a,g,d,e],[6,b,c,17361641137541017760,a,f,d,e],[6,b,c,17361641274979971264,a,f,d,e],[6,b,c,B,a,W,f,d],[6,b,c,B,a,X,f,e],[6,b,c,B,a,M,d,e],[6,b,c,B,a,H,f,d],[6,b,c,B,a,H,f,x],[6,b,c,B,a,H,a4,d],[6,b,c,B,a,H,g,d],[6,b,c,B,a,N,f,d],[6,b,c,B,a,N,d],[6,b,c,B,a,N,d,e],[6,b,c,B,a,N,d,q],[6,b,c,B,a,f,18422818331321958400,d],[6,b,c,B,a,f,18432388626559008768,d],[6,b,c,B,a,f,18432388629994982604,d],[6,b,c,B,a,f,j,e],[6,b,c,B,a,f,k,d],[6,b,c,B,a,f,d,i3],[6,b,c,B,a,f,d,18446742974197923840],[6,b,c,B,a,f,d,e],[6,b,c,B,a,f,d,18446744069431296255],[6,b,c,B,a,f,d,18446744070846240085],[6,b,c,B,a,f,d,Y],[6,b,c,B,a,f,d,18446744072648442048],[6,b,c,B,a,f,d,18446744072837188608],[6,b,c,B,a,f,d,U],[6,b,c,B,a,f,d,q]]
def K_124 : List ℕ := [6,b,c,B,a,f,d,y]
def S_124 : List (List ℕ) := [[6,b,c,B,a,f,Z,e],[6,b,c,B,a,f,18446639212082954240,e],[6,b,c,B,a,f,V,e],[6,b,c,B,a,f,h6,e],[6,b,c,B,a,f,18446726485818408960,e],[6,b,c,B,a,f,x,e],[6,b,c,B,a,f,x,q],[6,b,c,B,a,18420003542883434240,d,e],[6,b,c,B,a,a6,d,e],[6,b,c,B,a,18429010879577128704,d,e],[6,b,c,B,a,a7,d,e],[6,b,c,B,a,j,g,e],[6,b,c,B,a,18442520853825519360,d,e],[6,b,c,B,a,a5,d,e],[6,b,c,B,a,k,a4,d],[6,b,c,B,a,k,g,d],[6,b,c,B,a,a4,d,e],[6,b,c,B,a,a4,d,q],[6,b,c,B,a,a4,x,e],[6,b,c,B,a,g,d,e],[6,b,c,B,a,g,d,q],[6,b,c,B,a,g,x,e],[6,b,c,B,d9,f,d,e],[6,b,c,B,a1,g,d,e],[6,b,c,B,H,f,f6,d],[6,b,c,B,f,f6,d,e],[6,b,c,B,g,d,e,Q],[6,b,c,17361641477096141040,a,f,d,e],[6,b,c,17361641477111808240,a,f,d,e],[6,b,c,17361641477904543792,a,f,d,e],[6,b,c,17361641478443520080,a,f,d,e],[6,b,c,17361641479251984512,a,f,d,e],[6,b,c,17361641479251984512,a,f,d,Y],[6,b,c,17361641479780474880,a,f,d,e],[6,b,c,17361641479790919680,a,f,d,e],[6,b,c,b7,a,f,d,e],[6,b,c,b7,a,f,d,q],[6,b,c,b7,a,18442521884628156320,d,e],[6,b,c,b7,a,g,d,e],[6,b,c,b7,f,g,d,e],[6,b,c,b7,g,d,e],[6,b,c,b7,g,d,e,S],[6,b,c,17361641480317353984,a,f,d,e],[6,b,c,17361641480329887744,a,f,d,e],[6,b,c,17361641480329887744,a,f,d,U],[6,b,c,17361641480329937088,a,N,d,e]]
def K_125 : List ℕ := [6,b,c,17361641480329937088,a,f,d,e]
def S_125 : List (List ℕ) := [[6,b,c,17361641480329937088,a,18442521884630253504,d,e],[6,b,c,17361641480329937088,a,g,d,e],[6,b,c,17361641480868913376,a,f,d,e],[6,b,c,17361641480868913376,f,d,e],[6,b,c,17361641480868913376,f,d,e,S],[6,b,c,17361641480868913376,f,d,e,q],[6,b,c,17361641480868913376,f,d,e,18446744073423220462],[6,b,c,17361641481122611200,a,f,d,e],[6,b,c,17361641481122672640,a,f,d,e],[6,b,c,17361641481122672640,a,a4,d,e],[6,b,c,17361641481122672640,a,g,d,e],[6,b,c,17361641481133158560,a,f,d,e],[6,b,c,17361641481135255744,a,f,d,e],[6,b,c,b5,a,G,f,e],[6,b,c,b5,a,H,f,d],[6,b,c,b5,a,f,d,e],[6,b,c,b5,a,f,d,q],[6,b,c,b5,a,f,d,y],[6,b,c,b5,a,f,p,e],[6,b,c,b5,a,f,x,e],[6,b,c,b5,a,18442521884633399040,d,e],[6,b,c,b5,a,g,d,e],[6,b,c,b5,f,g,d,e],[6,b,c,b5,g,d,e],[6,b,c,b5,g,d,e,l],[6,b,c,g9,a,f,d,e],[6,b,c,g9,f,d,p,e],[6,b,c,g9,f,d,e],[6,b,c,g9,f,d,e,S],[6,b,c,g9,f,d,e,l],[6,b,c,g9,f,d,e,18446744073709529770],[6,b,c,h1,a,f,d,e],[6,b,c,h1,f,d,T,e],[6,b,c,h1,f,d,e],[6,b,c,h1,f,d,e,q],[6,b,c,h1,f,d,e,l],[6,b,c,h1,f,d,e,18446744073709538508],[6,b,c,17361641481138401280,a,f,d,e],[6,b,c,a,a,W,f,d],[6,b,c,a,a,X,f,e],[6,b,c,a,a,M,d,e],[6,b,c,a,a,N,d,e]]
def K_126 : List ℕ := [6,b,c,a,a,f,j,e]
def S_126 : List (List ℕ) := [[6,b,c,a,a,f,k,d],[6,b,c,a,a,f,d,e],[6,b,c,a,a,f,d,Y],[6,b,c,a,a,f,d,U],[6,b,c,a,a,f,d,y],[6,b,c,a,a,f,Z,e],[6,b,c,a,a,f,V,e],[6,b,c,a,a,f,x,e],[6,b,c,a,a,a6,d,e],[6,b,c,a,a,a7,d,e],[6,b,c,a,a,j,g,e],[6,b,c,a,a,a5,d,e],[6,b,c,a,a,k,g,d],[6,b,c,a,a,a4,d,e],[6,b,c,a,a,g,d,e],[6,b,c,a,17361641481138405375,f,d,e],[6,b,c,a,17361641481139384575,f,d,e],[6,b,c,a,17361641481188930547,f,d,e],[6,b,c,a,17361641481222616565,f,d,e],[6,b,c,a,17361641481306831610,f,d,e],[6,b,c,a,17361641481340517628,f,d,e],[6,b,c,a,17361641481390063600,f,d,e],[6,b,c,a,17361641481391042800,f,d,e],[6,b,c,a,17361641481391046655,f,d,e],[6,b,c,a,17361641481391046655,g,d,e],[6,b,c,a,17361641545562910975,f,d,e],[6,b,c,a,17361644792558187507,f,d,e],[6,b,c,a,17361647000171378165,f,d,e],[6,b,c,a,17361652519204354810,f,d,e],[6,b,c,a,17361654726817545468,f,d,e],[6,b,c,a,17361657973812822000,f,d,e],[6,b,c,a,17361658034195005440,f,d,e],[6,b,c,a,17361658034195070975,f,d,e],[6,b,c,a,17361658034195070975,f,e],[6,b,c,a,17361658038237327600,f,d,e],[6,b,c,a,17361658038237331455,f,d,e],[6,b,c,a,17361658038237331455,g,d,e],[6,b,c,a,17361658038489972735,f,d,e],[6,b,c,a,17362485918953631987,f,d,e],[6,b,c,a,17363048877497118965,f,d,e],[6,b,c,a,17364456273855836410,f,d,e],[6,b,c,a,17365019232399323388,f,d,e],[6,b,c,a,17365598692207165440,f,d,e],[6,b,c,a,17365599787423826175,f,d,e],[6,b,c,a,17365599787423826175,d,e]]
def K_127 : List ℕ := [6,b,c,a,17365863605790044400,f,d,e]
def S_127 : List (List ℕ) := [[6,b,c,a,17365863666171248640,f,d,e],[6,b,c,a,17365863666187960575,f,d,e],[6,b,c,a,17365863666187960575,d,e],[6,b,c,a,17365863670213570800,f,d,e],[6,b,c,a,b9,f,d,e],[6,b,c,a,b9,g,d,e],[6,b,c,a,b9,d,e],[6,b,c,a,17365863670466215935,f,d,e],[6,b,c,a,17365880162888974335,f,d,e],[6,b,c,a,17433981653976478193,f,d,e],[6,b,c,a,17506321826814554866,f,d,e],[6,b,c,a,17510262536618963712,f,d,e],[6,b,c,a,17524617979477881651,f,d,e],[6,b,c,a,17577817561837401072,f,d,e],[6,b,c,a,17578393774649966592,f,d,e],[6,b,c,a,17578450068786328371,f,d,e],[6,b,c,a,17578658688232845552,f,d,e],[6,b,c,a,17578661995559780352,17578661999652631539,f,d],[6,b,c,a,17578661995559780352,f,d],[6,b,c,a,17578661995559780352,f,d,e],[6,b,c,a,17578661996418773811,f,d,e],[6,b,c,a,17578661999602102512,f,d,e],[6,b,c,a,17578661999652631539,f,d,e],[6,b,c,a,17578661999652631539,g,d,e],[6,b,c,a,17578661999854747647,f,d,e],[6,b,c,a,17578675245331775487,f,d,e],[6,b,c,a,17582039750913553407,f,d,e],[6,b,c,a,17651002172490708212,f,d,e],[6,b,c,a,17654379923751630080,f,d,e],[6,b,c,a,17678305661849826645,f,d,e],[6,b,c,a,17721934948970067440,f,d,e],[6,b,c,a,17723071912712929280,17723342345328784885,f,e],[6,b,c,a,17723071912712929280,f,d,e],[6,b,c,a,17723071912712929280,f,e],[6,b,c,a,17723165736273532245,f,d,e],[6,b,c,a,17723336826295808240,f,d,e],[6,b,c,a,17723342341202247680,f,d,e],[6,b,c,a,17723342342633903445,f,d,e],[6,b,c,a,17723342345244569840,f,d,e],[6,b,c,a,17723342345328784885,f,d,e],[6,b,c,a,17723342345328784885,g,d,e],[6,b,c,a,17723342345497214975,f,d,e]]
def K_128 : List ℕ := [6,b,c,a,17723353383394738175,f,d,e]
def S_128 : List (List ℕ) := [[6,b,c,a,17726157138046219775,f,d,e],[6,b,c,a,17868022691004938231,f,d,e],[6,b,c,a,17870556004450629632,f,d,e],[6,b,c,a,17908837185407744136,f,d,e],[6,b,c,a,g1,f,d,e],[6,b,c,a,17940089119807373312,f,d,e],[6,b,c,a,17940239237504338056,f,d,e],[6,b,c,a,17940354033390252272,f,d,e],[6,b,c,a,17940362859665948672,f,d,e],[6,b,c,a,17940362861956597896,f,d,e],[6,b,c,a,17940362863708270832,f,d,e],[6,b,c,a,h2,f,d,e],[6,b,c,a,h2,f,d,Y],[6,b,c,a,h2,f,Z,e],[6,b,c,a,h2,g,d,e],[6,b,c,a,18014398513676288000,f,d,e],[6,b,c,a,18014585430653053440,f,d,e],[6,b,c,a,18014662396467015680,f,d,e],[6,b,c,a,18014673387388928000,W,f,d],[6,b,c,a,18014673387388928000,f,d,e],[6,b,c,a,18014673390241098240,f,d,e],[6,b,c,a,18014673391415521280,f,d,e],[6,b,c,a,18014673391583296000,W,f,d],[6,b,c,a,18014673391583296000,G,d,e],[6,b,c,a,18014673391583296000,f,d,e],[6,b,c,a,18014673391583296000,g,d,e],[6,b,c,a,18062249259728240640,f,d,e],[6,b,c,a,18062436906849446570,f,d,e],[6,b,c,a,18062513142518968320,f,d,e],[6,b,c,a,18062524863574179840,f,d,e],[6,b,c,a,18062524866437491370,f,d,e],[6,b,c,a,18062524867600773120,f,d,e],[6,b,c,a,18062524867779689130,f,d,e],[6,b,c,a,18062524867779689130,g,d,e],[6,b,c,a,18070969245931993800,f,d,e],[6,b,c,a,18080539541171272426,f,d,e],[6,b,c,a,18081952508102574080,f,d,e],[6,b,c,a,18082139425079339520,f,d,e],[6,b,c,a,18082217421685453040,f,d,e],[6,b,c,a,h4,e0,f,d],[6,b,c,a,h4,f,d],[6,b,c,a,h4,f,d,e],[6,b,c,a,18082228415443806720,f,d,e],[6,b,c,a,c2,f,d,e],[6,b,c,a,e0,G,d,e],[6,b,c,a,e0,f,d,e]]
def K_129 : List ℕ := [6,b,c,a,e0,g,d,e]
def S_129 : List (List ℕ) := [[6,b,c,a,18084480250975681272,f,d,e],[6,b,c,a,18084767253659648000,W,f,d],[6,b,c,a,18084767253659648000,f,d,e],[6,b,c,a,18084767256522915840,f,d,e],[6,b,c,a,18084767257701908480,f,d,e],[6,b,c,a,18084767257870336000,W,f,d],[6,b,c,a,18084767257870336000,G,f,e],[6,b,c,a,18084767257870336000,f,d,e],[6,b,c,a,18084767257870336000,f,p,e],[6,b,c,a,18084767257870336000,g,d,e],[6,b,c,a,18084954900780810240,f,d,e],[6,b,c,a,18084954903644121770,f,d,e],[6,b,c,a,18084954904823070720,f,d,e],[6,b,c,a,18084954904991541930,f,d,e],[6,b,c,a,18084954904991541930,f,d,y],[6,b,c,a,18084954904991541930,a5,d,e],[6,b,c,a,18084954904991541930,g,d,e],[6,b,c,a,18084988019189401800,f,d,e],[6,b,c,a,18085025548613642986,f,d,e],[6,b,c,a,18085032167242465280,f,d,e],[6,b,c,a,18085032170105733120,f,d,e],[6,b,c,a,18085032171284787440,f,d,e],[6,b,c,a,18085032171453214960,f,d,e],[6,b,c,a,18085032171453214960,g,d,e],[6,b,c,a,18085041001905977592,f,d,e],[6,b,c,a,18085042135777344000,f,d,e],[6,b,c,a,18085042865921784490,f,d,e],[6,b,c,a,18085043166569495280,f,d,e],[6,b,c,a,W,W,f,d],[6,b,c,a,W,18085043208171727530,f,d],[6,b,c,a,W,e6,f,d],[6,b,c,a,W,a0,f,d],[6,b,c,a,W,a0,f,c1],[6,b,c,a,W,a0,g,d],[6,b,c,a,W,a1,f,d],[6,b,c,a,W,18374403900029324492,f,d],[6,b,c,a,W,18374403900871474942,f,d],[6,b,c,a,W,G,f,d],[6,b,c,a,W,H,f,d],[6,b,c,a,W,f,f,d],[6,b,c,a,W,f,a8,d],[6,b,c,a,W,f,a9,d],[6,b,c,a,W,f,g,d],[6,b,c,a,W,f,18445336677334449920,d],[6,b,c,a,W,f,d0,d],[6,b,c,a,W,f,b1,d],[6,b,c,a,W,f,d]]
def K_130 : List ℕ := [6,b,c,a,W,f,d,d]
def S_130 : List (List ℕ) := [[6,b,c,a,W,f,d,p],[6,b,c,a,W,f,d,T],[6,b,c,a,W,f,d,R],[6,b,c,a,W,f,d,c1],[6,b,c,a,W,f,d,18446738554676574970],[6,b,c,a,W,f,d,b2],[6,b,c,a,W,f,d,e],[6,b,c,a,W,f,d,S],[6,b,c,a,W,f,d,q],[6,b,c,a,W,f,d,Q],[6,b,c,a,W,f,d,18446744073625336570],[6,b,c,a,W,f,d,b3],[6,b,c,a,W,f,d,l],[6,b,c,a,W,f,c1],[6,b,c,a,W,f,c1,e],[6,b,c,a,W,g,d],[6,b,c,a,W,g,d,e],[6,b,c,a,18085043208171727530,f,d,e],[6,b,c,a,18085043208171727530,f,d,q],[6,b,c,a,18085043208171727530,f,x,e],[6,b,c,a,18085043208171727530,a4,d,e],[6,b,c,a,18085043208171727530,g,d,e],[6,b,c,a,18085043208677017800,f,d,e],[6,b,c,a,18085043209249680106,f,d,e],[6,b,c,a,e6,f,d,e],[6,b,c,a,e6,f,d,l],[6,b,c,a,e6,f,V,e],[6,b,c,a,e6,g,d,e],[6,b,c,a,18085043209485482232,f,d,e],[6,b,c,a,18085043209502784000,f,d,e],[6,b,c,a,18085043209513925290,f,d,e],[6,b,c,a,18085043209518512880,f,d,e],[6,b,c,a,18085043209519104000,f,d,e],[6,b,c,a,18085043209519147690,f,d,e],[6,b,c,a,18085043209519165680,f,d,e],[6,b,c,a,a0,X,f,e],[6,b,c,a,a0,18302908165848628736,d,e],[6,b,c,a,a0,18374123533996261376,f,e],[6,b,c,a,a0,18374403896593350656,f,d],[6,b,c,a,a0,M,d,e],[6,b,c,a,a0,18374961361856821760,d,e],[6,b,c,a,a0,N,d,e],[6,b,c,a,a0,f,j,e],[6,b,c,a,a0,f,k,d],[6,b,c,a,a0,f,c4,e]]
def K_131 : List ℕ := [6,b,c,a,a0,f,d2,d]
def S_131 : List (List ℕ) := [[6,b,c,a,a0,f,d,18446738550381608960],[6,b,c,a,a0,f,d,e],[6,b,c,a,a0,f,d,18446744069498799365],[6,b,c,a,a0,f,d,Y],[6,b,c,a,a0,f,d,U],[6,b,c,a,a0,f,d,y],[6,b,c,a,a0,f,Z,e],[6,b,c,a,a0,f,V,e],[6,b,c,a,a0,f,x,e],[6,b,c,a,a0,f,c1,e],[6,b,c,a,a0,a6,d,e],[6,b,c,a,a0,a7,d,e],[6,b,c,a,a0,j,g,e],[6,b,c,a,a0,a5,d,e],[6,b,c,a,a0,k,g,d],[6,b,c,a,a0,a4,d,e],[6,b,c,a,a0,g,d,e],[6,b,c,a,18085043209603383295,f,d,e],[6,b,c,a,18085048728552144895,f,d,e],[6,b,c,a,18086450605877885695,f,d,e],[6,b,c,a,18157383382357244923,f,d,e],[6,b,c,a,18158513701785698304,X,f,e],[6,b,c,a,18158513701785698304,f,d,e],[6,b,c,a,18158738002157816832,f,d,e],[6,b,c,a,18158777584576425984,f,d,e],[6,b,c,a,18158790774488039424,f,d,e],[6,b,c,a,18158790777910643712,f,d,e],[6,b,c,a,18158790778514632704,f,d,e],[6,b,c,a,18158790778715962368,X,f,e],[6,b,c,a,18158790778715962368,H,d,e],[6,b,c,a,18158790778715962368,f,d,e],[6,b,c,a,18158790778715962368,g,d,e],[6,b,c,a,18206079296368868520,f,d,e],[6,b,c,a,18215934597048041472,f,d,e],[6,b,c,a,18216159773593488588,f,d,e],[6,b,c,a,18216198479838769152,f,d,e],[6,b,c,a,18216212545910341632,f,d,e],[6,b,c,a,18216212549346315468,f,d,e],[6,b,c,a,18216212549936934912,f,d,e],[6,b,c,a,18216212550151634124,f,d,e],[6,b,c,a,18216212550151634124,g,d,e],[6,b,c,a,18225219886847425772,f,d,e],[6,b,c,a,h5,d9,f,e],[6,b,c,a,h5,f,d,e],[6,b,c,a,h5,f,e],[6,b,c,a,18226291996584102912,f,d,e]]
def K_132 : List ℕ := [6,b,c,a,c3,f,d,e]
def S_132 : List (List ℕ) := [[6,b,c,a,18226345799690747904,f,d,e],[6,b,c,a,18226345803113352192,f,d,e],[6,b,c,a,18226345803733070064,f,d,e],[6,b,c,a,d9,H,d,e],[6,b,c,a,d9,f,d,e],[6,b,c,a,d9,g,d,e],[6,b,c,a,18228597638108347640,f,d,e],[6,b,c,a,18229445391688925184,X,f,e],[6,b,c,a,18229445391688925184,f,d,e],[6,b,c,a,18229445395124846592,f,d,e],[6,b,c,a,18229445395731185664,f,d,e],[6,b,c,a,X,X,f,e],[6,b,c,a,X,18229670572478745804,f,e],[6,b,c,a,X,e7,f,e],[6,b,c,a,X,18229723550950883328,f,e],[6,b,c,a,X,a1,f,e],[6,b,c,a,X,a1,f,c0],[6,b,c,a,X,a1,g,e],[6,b,c,a,X,18374311181117467306,f,e],[6,b,c,a,X,18374403900871474942,f,e],[6,b,c,a,X,G,f,e],[6,b,c,a,X,H,f,e],[6,b,c,a,X,f,f,e],[6,b,c,a,X,f,a8,e],[6,b,c,a,X,f,a9,e],[6,b,c,a,X,f,g,e],[6,b,c,a,X,f,18445898553562562304,e],[6,b,c,a,X,f,d1,e],[6,b,c,a,X,f,b1,e],[6,b,c,a,X,f,d,e],[6,b,c,a,X,f,d,c0],[6,b,c,a,X,f,p,e],[6,b,c,a,X,f,T,e],[6,b,c,a,X,f,R,e],[6,b,c,a,X,f,18446740762289765628,e],[6,b,c,a,X,f,b2,e],[6,b,c,a,X,f,e],[6,b,c,a,X,f,e,e],[6,b,c,a,X,f,e,S],[6,b,c,a,X,f,e,q],[6,b,c,a,X,f,e,Q],[6,b,c,a,X,f,e,c0],[6,b,c,a,X,f,e,18446744073659022588],[6,b,c,a,X,f,e,b3],[6,b,c,a,X,f,e,l],[6,b,c,a,X,f,c0]]
def K_133 : List ℕ := [6,b,c,a,X,g,d,e]
def S_133 : List (List ℕ) := [[6,b,c,a,X,g,e],[6,b,c,a,18229630835441313960,f,d,e],[6,b,c,a,18229670568234319872,f,d,e],[6,b,c,a,18229670571670293708,f,d,e],[6,b,c,a,18229670572276580352,f,d,e],[6,b,c,a,18229670572478745804,f,d,e],[6,b,c,a,18229670572478745804,f,d,y],[6,b,c,a,18229670572478745804,f,p,e],[6,b,c,a,18229670572478745804,a5,d,e],[6,b,c,a,18229670572478745804,g,d,e],[6,b,c,a,18229705894289796332,f,d,e],[6,b,c,a,18229710305271742464,f,d,e],[6,b,c,a,18229710308707663872,f,d,e],[6,b,c,a,18229710309314064624,f,d,e],[6,b,c,a,e7,f,d,e],[6,b,c,a,e7,f,d,U],[6,b,c,a,e7,f,e,l],[6,b,c,a,e7,g,d,e],[6,b,c,a,18229719139968940280,f,d,e],[6,b,c,a,18229722472863562752,f,d,e],[6,b,c,a,18229723349036891340,f,d,e],[6,b,c,a,18229723503655714032,f,d,e],[6,b,c,a,18229723550950883328,H,f,d],[6,b,c,a,18229723550950883328,f,d,e],[6,b,c,a,18229723550950883328,f,d,q],[6,b,c,a,18229723550950883328,g,d,e],[6,b,c,a,18229723553780508840,f,d,e],[6,b,c,a,18229723554386857164,f,d,e],[6,b,c,a,18229723554386857164,f,x,e],[6,b,c,a,18229723554386857164,a4,d,e],[6,b,c,a,18229723554386857164,g,d,e],[6,b,c,a,18229723554925833452,f,d,e],[6,b,c,a,18229723554993205488,f,d,e],[6,b,c,a,18229723554993205488,g,d,e],[6,b,c,a,18229723555127949560,f,d,e],[6,b,c,a,18229723555178806272,f,d,e],[6,b,c,a,18229723555192175820,f,d,e],[6,b,c,a,18229723555194535152,f,d,e],[6,b,c,a,18229723555195256832,f,d,e],[6,b,c,a,18229723555195309260,f,d,e],[6,b,c,a,18229723555195318512,f,d,e],[6,b,c,a,a1,18302908165848628736,d,e],[6,b,c,a,a1,18374123533996261376,f,e],[6,b,c,a,a1,18374403896593350656,f,d],[6,b,c,a,a1,M,d,e],[6,b,c,a,a1,N,d,e]]
def K_134 : List ℕ := [6,b,c,a,a1,18374966859364629504,d,e]
def S_134 : List (List ℕ) := [[6,b,c,a,a1,f,j,e],[6,b,c,a,a1,f,k,d],[6,b,c,a,a1,f,d3,e],[6,b,c,a,a1,f,c5,d],[6,b,c,a,a1,f,18446462602977214464,e],[6,b,c,a,a1,f,d,e],[6,b,c,a,a1,f,d,Y],[6,b,c,a,a1,f,d,U],[6,b,c,a,a1,f,d,y],[6,b,c,a,a1,f,d,c0],[6,b,c,a,a1,f,18446465914447528707,e],[6,b,c,a,a1,f,Z,e],[6,b,c,a,a1,f,V,e],[6,b,c,a,a1,f,x,e],[6,b,c,a,a1,a6,d,e],[6,b,c,a,a1,a7,d,e],[6,b,c,a,a1,j,g,e],[6,b,c,a,a1,a5,d,e],[6,b,c,a,a1,k,g,d],[6,b,c,a,a1,a4,d,e],[6,b,c,a,a1,g,d,e],[6,b,c,a,18229723555245850623,f,d,e],[6,b,c,a,18229726866615107583,f,d,e],[6,b,c,a,18230567993010552063,f,d,e],[6,b,c,a,18302063728033398269,f,d,e],[6,b,c,a,18302908165848628736,18374403900871474942,d,e],[6,b,c,a,18302908165848628736,f,d,e],[6,b,c,a,18302908165848628736,d,e],[6,b,c,a,18350759642045021866,f,d,e],[6,b,c,a,18360329937284300492,f,d,e],[6,b,c,a,18369900232523579118,f,d,e],[6,b,c,a,18370463191067066096,f,d,e],[6,b,c,a,18370463191067066096,d,e],[6,b,c,a,18373277983784500986,f,d,e],[6,b,c,a,18373840942327987964,f,d,e],[6,b,c,a,18374123533996261376,18374403900871474942,f,e],[6,b,c,a,18374123533996261376,f,d,e],[6,b,c,a,18374123533996261376,f,e],[6,b,c,a,18374311181117467306,f,d,e],[6,b,c,a,18374348710541708492,f,d,e],[6,b,c,a,18374386239965949678,f,d,e],[6,b,c,a,18374388447579140336,f,d,e],[6,b,c,a,18374399485645093626,f,d,e]]
def K_135 : List ℕ := [6,b,c,a,18374401693258284284,f,d,e]
def S_135 : List (List ℕ) := [[6,b,c,a,18374403896593350656,18374403900871474942,f,d],[6,b,c,a,18374403896593350656,f,d],[6,b,c,a,18374403896593350656,f,d,e],[6,b,c,a,18374403899456662186,f,d,e],[6,b,c,a,18374403900029324492,f,d,e],[6,b,c,a,18374403900601986798,f,d,e],[6,b,c,a,18374403900635672816,f,d,e],[6,b,c,a,18374403900804102906,f,d,e],[6,b,c,a,18374403900837788924,f,d,e],[6,b,c,a,18374403900871474942,f,d,e],[6,b,c,a,18374403900871474942,g,d,e],[6,b,c,a,18374686479671623680,f,d,e],[6,b,c,a,18374686479671623680,g,d,e],[6,b,c,a,18374686482523750400,f,d,e],[6,b,c,a,18374686483094175744,N,d,e],[6,b,c,a,18374686483094175744,f,d,e],[6,b,c,a,18374686483698155520,f,d,e],[6,b,c,a,G,M,d,e],[6,b,c,a,G,H,f,l],[6,b,c,a,G,18374966857988876800,d,e],[6,b,c,a,G,N,d,e],[6,b,c,a,G,f,j,e],[6,b,c,a,G,f,k,d],[6,b,c,a,G,f,18446462602775101440,e],[6,b,c,a,G,f,d,e],[6,b,c,a,G,f,d,Y],[6,b,c,a,G,f,d,18446744072837136384],[6,b,c,a,G,f,d,U],[6,b,c,a,G,f,d,18446744073441116160],[6,b,c,a,G,f,d,y],[6,b,c,a,G,f,18446479160126672655,e],[6,b,c,a,G,f,Z,e],[6,b,c,a,G,f,V,e],[6,b,c,a,G,f,18446687779573137408,e],[6,b,c,a,G,f,x,e],[6,b,c,a,G,f,18446742978492825600,e],[6,b,c,a,G,f,e,y],[6,b,c,a,G,f,e,l],[6,b,c,a,G,f,q,l],[6,b,c,a,G,f,y],[6,b,c,a,G,f,Q,l],[6,b,c,a,G,18398892597513158485,d,e],[6,b,c,a,G,a6,d,e],[6,b,c,a,G,a7,d,e],[6,b,c,a,G,j,g,e]]
def K_136 : List ℕ := [6,b,c,a,G,a5,d,e]
def S_136 : List (List ℕ) := [[6,b,c,a,G,k,g,d],[6,b,c,a,G,a4,d,e],[6,b,c,a,G,g,d,e],[6,b,c,a,G,g,e,l],[6,b,c,a,18374686483949879040,f,d,e],[6,b,c,a,18374686483966525440,f,18374966859431673855,e],[6,b,c,a,18374686483966525440,f,d,e],[6,b,c,a,18374686483966525440,f,e],[6,b,c,a,18374686483966590975,f,d,e],[6,b,c,a,18374702976624234240,f,d,e],[6,b,c,a,18374702976624234240,d,18446479160126672655,e],[6,b,c,a,18374702976624234240,d,e],[6,b,c,a,18374742559042843392,f,d,e],[6,b,c,a,18374779942438196480,f,d,e],[6,b,c,a,18374836017531226112,f,d,e],[6,b,c,a,18374836017531226112,f,Z,e],[6,b,c,a,18374862405810298880,f,d,e],[6,b,c,a,18374873396648345600,M,d,e],[6,b,c,a,18374873396648345600,f,d,e],[6,b,c,a,18374873399500515840,f,d,e],[6,b,c,a,18374873400926535680,f,d,e],[6,b,c,a,18374873400926535680,f,V,e],[6,b,c,a,M,M,d,e],[6,b,c,a,M,H,d,e],[6,b,c,a,M,f,d,e],[6,b,c,a,M,f,e,l],[6,b,c,a,M,18422724877122972330,d,e],[6,b,c,a,M,a8,d,e],[6,b,c,a,M,18432369939152957132,d,e],[6,b,c,a,M,a9,d,e],[6,b,c,a,M,e4,d,e],[6,b,c,a,M,g,d,e],[6,b,c,a,M,b1,d,e],[6,b,c,a,M,d,d,e],[6,b,c,a,M,d,18446649520004508160,e],[6,b,c,a,M,d,i3,e],[6,b,c,a,M,d,p,e],[6,b,c,a,M,d,T,e],[6,b,c,a,M,d,18446725308997431022,e],[6,b,c,a,M,d,R,e],[6,b,c,a,M,d,18446738554676574970,e],[6,b,c,a,M,d,b2,e],[6,b,c,a,M,d,18446743708637331370,e],[6,b,c,a,M,d,e]]
def K_137 : List ℕ := [6,b,c,a,M,d,e,e]
def S_137 : List (List ℕ) := [[6,b,c,a,M,d,e,S],[6,b,c,a,M,d,e,q],[6,b,c,a,M,d,e,Q],[6,b,c,a,M,d,e,18446744073692817920],[6,b,c,a,M,d,e,b3],[6,b,c,a,M,d,e,l],[6,b,c,a,M,d,e,18446744073709529770],[6,b,c,a,M,p,T,e],[6,b,c,a,M,p,e,l],[6,b,c,a,M,e,l],[6,b,c,a,18374897590182395904,f,d,e],[6,b,c,a,18374910780043689984,f,d,e],[6,b,c,a,18374910783466294272,f,d,e],[6,b,c,a,18374910784321880064,f,d,e],[6,b,c,a,18374910784321932288,H,d,e],[6,b,c,a,18374910784321932288,f,d,e],[6,b,c,a,18374910784321932288,g,d,e],[6,b,c,a,18374948167717285376,f,d,e],[6,b,c,a,18374948167717285376,d,p,e],[6,b,c,a,18374948167717285376,d,T,e],[6,b,c,a,18374948167717285376,d,18446725308997431022,e],[6,b,c,a,18374948167717285376,d,e],[6,b,c,a,18374950362462289920,f,d,e],[6,b,c,a,18374950366488883200,f,d,e],[6,b,c,a,18374950366740480000,f,d,e],[6,b,c,a,18374950366740480000,f,x,e],[6,b,c,a,18374950366740541440,f,d,e],[6,b,c,a,18374950366740541440,f,e,l],[6,b,c,a,18374950366740541440,g,d,e],[6,b,c,a,18374961361856821760,f,d,e],[6,b,c,a,18374961361856821760,d,p,e],[6,b,c,a,18374961361856821760,d,R,e],[6,b,c,a,18374961361856821760,d,18446738554676574970,e],[6,b,c,a,18374961361856821760,d,e],[6,b,c,a,18374963560880077824,f,d,e],[6,b,c,a,H,N,d,e],[6,b,c,a,H,f,j,e],[6,b,c,a,H,f,k,d],[6,b,c,a,H,f,d,18446727512315658240],[6,b,c,a,H,f,d,x],[6,b,c,a,H,f,d,e],[6,b,c,a,H,f,d,18446744069667229455],[6,b,c,a,H,f,d,Y]]
def K_138 : List ℕ := [6,b,c,a,H,f,d,18446744072277852160]
def S_138 : List (List ℕ) := [[6,b,c,a,H,f,d,U],[6,b,c,a,H,f,d,y],[6,b,c,a,H,f,d,18446744073692774400],[6,b,c,a,H,f,d,l],[6,b,c,a,H,f,Z,e],[6,b,c,a,H,f,18446649520004464640,e],[6,b,c,a,H,f,V,e],[6,b,c,a,H,f,p,l],[6,b,c,a,H,f,18446726485818408960,e],[6,b,c,a,H,f,x],[6,b,c,a,H,f,x,e],[6,b,c,a,H,f,R,l],[6,b,c,a,H,18389322302273879859,d,e],[6,b,c,a,H,a6,d,e],[6,b,c,a,H,a7,d,e],[6,b,c,a,H,j,g,e],[6,b,c,a,H,a5,d,e],[6,b,c,a,H,k,g,d],[6,b,c,a,H,a4,d,e],[6,b,c,a,H,g,d,e],[6,b,c,a,H,g,d,l],[6,b,c,a,18374966855136771840,f,d,e],[6,b,c,a,18374966855388368640,f,d,e],[6,b,c,a,18374966855388368640,d,e],[6,b,c,a,18374966855388368640,d,e,18446744069667229455],[6,b,c,a,18374966855992357632,f,d,e],[6,b,c,a,18374966856562791680,f,d,e],[6,b,c,a,18374966857418442752,f,d,e],[6,b,c,a,18374966857418442752,f,d,Y],[6,b,c,a,18374966857821102080,f,d,e],[6,b,c,a,18374966857988833280,f,d,e],[6,b,c,a,18374966857988876800,f,d,e],[6,b,c,a,18374966857988876800,g,d,e],[6,b,c,a,18374966858357981184,f,d,e],[6,b,c,a,18374966858559258624,f,d,e],[6,b,c,a,18374966858559258624,f,d,U],[6,b,c,a,N,N,d,e],[6,b,c,a,N,f,d,e],[6,b,c,a,N,f,d,l],[6,b,c,a,N,18422818335326138026,d,e],[6,b,c,a,N,a8,d,e],[6,b,c,a,N,18432388629994982604,d,e],[6,b,c,a,N,a9,d,e],[6,b,c,a,N,e5,d,e],[6,b,c,a,N,g,d,e]]
def K_139 : List ℕ := [6,b,c,a,N,b1,d,e]
def S_139 : List (List ℕ) := [[6,b,c,a,N,i1,d,e],[6,b,c,a,N,d,d,e],[6,b,c,a,N,d,p,e],[6,b,c,a,N,d,T,e],[6,b,c,a,N,d,R,e],[6,b,c,a,N,d,18446742978492877824,e],[6,b,c,a,N,d,b2,e],[6,b,c,a,N,d,e],[6,b,c,a,N,d,e,e],[6,b,c,a,N,d,e,S],[6,b,c,a,N,d,e,18446744072837188608],[6,b,c,a,N,d,e,q],[6,b,c,a,N,d,e,18446744073423220462],[6,b,c,a,N,d,e,Q],[6,b,c,a,N,d,e,18446744073659022588],[6,b,c,a,N,d,e,b3],[6,b,c,a,N,d,e,18446744073706209228],[6,b,c,a,N,d,e,l],[6,b,c,a,N,d,e,18446744073709538508],[6,b,c,a,N,d,S,q],[6,b,c,a,N,d,q,l],[6,b,c,a,N,d,l],[6,b,c,a,18374966859129744896,f,d,e],[6,b,c,a,18374966859129744896,d,e],[6,b,c,a,18374966859129744896,d,e,S],[6,b,c,a,18374966859129744896,d,e,q],[6,b,c,a,18374966859129744896,d,e,18446744073423220462],[6,b,c,a,18374966859163238400,f,d,e],[6,b,c,a,18374966859163238400,f,d,y],[6,b,c,a,18374966859163299840,f,d,e],[6,b,c,a,18374966859163299840,f,d,l],[6,b,c,a,18374966859163299840,g,d,e],[6,b,c,a,18374966859331074560,f,d,e],[6,b,c,a,18374966859364629504,f,d,e],[6,b,c,a,18374966859364629504,d,e],[6,b,c,a,18374966859364629504,d,e,q],[6,b,c,a,18374966859364629504,d,e,Q],[6,b,c,a,18374966859364629504,d,e,18446744073659022588],[6,b,c,a,18374966859414896640,f,d,e],[6,b,c,a,18374966859414896640,g,d,e],[6,b,c,a,18374966859414940160,f,d,e],[6,b,c,a,18374966859414940160,d,p,e]]
def K_140 : List ℕ := [6,b,c,a,18374966859414940160,d,e]
def S_140 : List (List ℕ) := [[6,b,c,a,18374966859414940160,d,e,S],[6,b,c,a,18374966859414940160,d,e,l],[6,b,c,a,18374966859414940160,d,e,18446744073709529770],[6,b,c,a,18374966859414948864,f,d,e],[6,b,c,a,18374966859414948864,d,T,e],[6,b,c,a,18374966859414948864,d,e],[6,b,c,a,18374966859414948864,d,e,q],[6,b,c,a,18374966859414948864,d,e,l],[6,b,c,a,18374966859414948864,d,e,18446744073709538508],[6,b,c,a,18374966859414958080,f,d,e],[6,b,c,a,f,f,j,e],[6,b,c,a,f,f,k,d],[6,b,c,a,f,f,d,e],[6,b,c,a,f,f,d,Y],[6,b,c,a,f,f,d,U],[6,b,c,a,f,f,d,y],[6,b,c,a,f,f,Z,e],[6,b,c,a,f,f,V,e],[6,b,c,a,f,f,x,e],[6,b,c,a,f,18374966859414962175,d,e],[6,b,c,a,f,18374966859415944975,d,e],[6,b,c,a,f,18374966859418304307,d,e],[6,b,c,a,f,18374966859420532565,d,e],[6,b,c,a,f,18374966859426103210,d,e],[6,b,c,a,f,18374966859428331468,d,e],[6,b,c,a,f,18374966859430690800,d,e],[6,b,c,a,f,18374966859431673600,d,e],[6,b,c,a,f,18374966859431673855,d,e],[6,b,c,a,f,18374966923839471375,d,e],[6,b,c,a,f,18374967078458294067,d,e],[6,b,c,a,f,18374967224487182165,d,e],[6,b,c,a,f,18374967589559402410,d,e],[6,b,c,a,f,18374967735588290508,d,e],[6,b,c,a,f,18374967890207113200,d,e],[6,b,c,a,f,18374967950353367040,18374967954631622655,d],[6,b,c,a,f,18374967950353367040,d],[6,b,c,a,f,18374967950353367040,d,e],[6,b,c,a,f,18374967950353432575,d,e],[6,b,c,a,f,18374967954631622400,d,e],[6,b,c,a,f,18374967954631622655,d,e],[6,b,c,a,f,18374967954648334335,d,e],[6,b,c,a,f,18375811297230192387,d,e],[6,b,c,a,f,18376374255773679365,d,e],[6,b,c,a,f,18377781652132396810,d,e],[6,b,c,a,f,18378344610675883788,d,e]]
def K_141 : List ℕ := [6,b,c,a,f,18378908608601456640,d,e]
def S_141 : List (List ℕ) := [[6,b,c,a,f,18378925165700386575,d,e],[6,b,c,a,f,18379188984066604800,d,e],[6,b,c,a,f,18379189044211875840,d,e],[6,b,c,a,f,18379189044464520975,d,e],[6,b,c,a,f,18379189048490131200,d,e],[6,b,c,a,f,18379189048491114255,d,e],[6,b,c,a,f,18379189048506843135,d,e],[6,b,c,a,f,18379190079283265535,d,e],[6,b,c,a,f,18379752007034601233,d,e],[6,b,c,a,f,18384537154654240546,d,e],[6,b,c,a,f,18388477864458649392,d,e],[6,b,c,a,f,18389041707765399552,d,e],[6,b,c,a,f,18389098001901761331,d,e],[6,b,c,a,f,18389322083230547712,d,e],[6,b,c,a,f,18389322297992282112,d,e],[6,b,c,a,f,18389322298851275571,d,e],[6,b,c,a,f,18389322302270537472,d,e],[6,b,c,a,f,18389322302273879859,d,e],[6,b,c,a,f,18389322302287249407,d,e],[6,b,c,a,f,18389323178447208447,d,e],[6,b,c,a,f,18392700053534801727,d,e],[6,b,c,a,f,18394107449893519172,d,e],[6,b,c,a,f,18397485201154441040,d,e],[6,b,c,a,f,18398611856975790080,d,e],[6,b,c,a,f,18398705680536393045,d,e],[6,b,c,a,f,18398892232440938240,d,e],[6,b,c,a,f,18398892593229332480,d,e],[6,b,c,a,f,18398892594660988245,d,e],[6,b,c,a,f,18398892597507587840,d,e],[6,b,c,a,f,18398892597513158485,d,e],[6,b,c,a,f,18398892597524299775,d,e],[6,b,c,a,f,18398893327657598975,d,e],[6,b,c,a,f,18401707390230593375,d,e],[6,b,c,a,f,18408462892752437111,d,e],[6,b,c,a,f,18410996206198128512,d,e],[6,b,c,a,f,18412967080791375872,d,e],[6,b,c,a,f,18413117198488340616,d,e],[6,b,c,a,f,18413247456256524032,d,e],[6,b,c,a,f,18413248036084908032,d,e],[6,b,c,a,f,18413248038375557256,d,e],[6,b,c,a,f,18413248040363163392,d,e],[6,b,c,a,f,18413248040372076424,d,e],[6,b,c,a,f,18413248040372076424,d,Y],[6,b,c,a,f,18413248040372076424,Z,e],[6,b,c,a,f,18419722480234004480,d,e],[6,b,c,a,f,18419899089289257120,d,e],[6,b,c,a,f,18420002855699152640,d,e],[6,b,c,a,f,18420003538605178880,d,e]]
def K_142 : List ℕ := [6,b,c,a,f,18420003541300060320,d,e]
def S_142 : List (List ℕ) := [[6,b,c,a,f,18420003542883434240,d,e],[6,b,c,a,f,a6,d,e],[6,b,c,a,f,18422255377067868072,d,e],[6,b,c,a,f,18422537225712435200,d,e],[6,b,c,a,f,18422537228575703040,d,e],[6,b,c,a,f,18422537229990625280,d,e],[6,b,c,a,f,18422537230001766400,d,e],[6,b,c,a,f,18422537230001766400,p,e],[6,b,c,a,f,18422537230001766400,e,l],[6,b,c,a,f,18422724872833597440,d,e],[6,b,c,a,f,18422724875696908970,d,e],[6,b,c,a,f,18422724877111787520,d,e],[6,b,c,a,f,18422724877122972330,d,e],[6,b,c,a,f,18422724877122972330,e,l],[6,b,c,a,f,18422762114489437320,d,e],[6,b,c,a,f,18422799643913678506,d,e],[6,b,c,a,f,18422801799987261600,d,e],[6,b,c,a,f,18422812838053214890,d,e],[6,b,c,a,f,18422817601177518080,d,e],[6,b,c,a,f,18422817604040785920,d,e],[6,b,c,a,f,18422817605455773440,d,e],[6,b,c,a,f,18422817605466914560,d,e],[6,b,c,a,f,18422818189582466952,d,e],[6,b,c,a,f,18422818292661682080,d,e],[6,b,c,a,f,18422818331321958400,d,e],[6,b,c,a,f,18422818331321958400,d,S],[6,b,c,a,f,18422818331321958400,d,l],[6,b,c,a,f,18422818334185269930,d,e],[6,b,c,a,f,18422818334753475720,d,e],[6,b,c,a,f,18422818335326138026,d,e],[6,b,c,a,f,18422818335359037600,d,e],[6,b,c,a,f,18422818335527467690,d,e],[6,b,c,a,f,18422818335600213760,d,e],[6,b,c,a,f,18422818335600213760,V,e],[6,b,c,a,f,18422818335609126792,d,e],[6,b,c,a,f,18422818335610699680,d,e],[6,b,c,a,f,18422818335611289600,d,e],[6,b,c,a,f,18422818335611333290,d,e],[6,b,c,a,f,18422818335611354880,d,e],[6,b,c,a,f,a8,18441677528422547456,e],[6,b,c,a,f,a8,18441958921796059136,d],[6,b,c,a,f,a8,j,e],[6,b,c,a,f,a8,k,d],[6,b,c,a,f,a8,c4,e],[6,b,c,a,f,a8,d2,d],[6,b,c,a,f,a8,d,e],[6,b,c,a,f,a8,d,Y],[6,b,c,a,f,a8,d,U]]
def K_143 : List ℕ := [6,b,c,a,f,a8,d,y]
def S_143 : List (List ℕ) := [[6,b,c,a,f,a8,Z,e],[6,b,c,a,f,a8,V,e],[6,b,c,a,f,a8,x,e],[6,b,c,a,f,18422818335616925695,d,e],[6,b,c,a,f,18422818700683575295,d,e],[6,b,c,a,f,18424225731970072495,d,e],[6,b,c,a,f,18427603483230994363,d,e],[6,b,c,a,f,18428729679490842624,d,e],[6,b,c,a,f,18428941610357145792,d,e],[6,b,c,a,f,18429010054955990784,d,e],[6,b,c,a,f,18429010875298873344,d,e],[6,b,c,a,f,18429010878532731072,d,e],[6,b,c,a,f,18429010879577128704,d,e],[6,b,c,a,f,a7,d,e],[6,b,c,a,f,18431262713763659720,d,e],[6,b,c,a,f,18432107374920597504,d,e],[6,b,c,a,f,18432107378356518912,d,e],[6,b,c,a,f,18432107379198787584,d,e],[6,b,c,a,f,18432107379212156928,d,e],[6,b,c,a,f,18432107379212156928,T,e],[6,b,c,a,f,18432107379212156928,e,l],[6,b,c,a,f,18432294880304474760,d,e],[6,b,c,a,f,18432332551465992192,d,e],[6,b,c,a,f,18432332554901966028,d,e],[6,b,c,a,f,18432332555744182272,d,e],[6,b,c,a,f,18432332555757604044,d,e],[6,b,c,a,f,18432369939152957132,d,e],[6,b,c,a,f,18432372086636605632,d,e],[6,b,c,a,f,18432385332315749580,d,e],[6,b,c,a,f,18432387750385680384,d,e],[6,b,c,a,f,18432387753821601792,d,e],[6,b,c,a,f,18432387754663935744,d,e],[6,b,c,a,f,18432387754677305088,d,e],[6,b,c,a,f,18432387754677305088,d,U],[6,b,c,a,f,18432388338792857480,d,e],[6,b,c,a,f,18432388579311026112,d,e],[6,b,c,a,f,18432388626559008768,d,e],[6,b,c,a,f,18432388626559008768,d,q],[6,b,c,a,f,18432388626559008768,d,l],[6,b,c,a,f,18432388629420092040,d,e],[6,b,c,a,f,18432388629994982604,d,e],[6,b,c,a,f,18432388629994982604,d,l],[6,b,c,a,f,18432388630565416652,d,e],[6,b,c,a,f,18432388630598185152,d,e],[6,b,c,a,f,18432388630800301260,d,e],[6,b,c,a,f,18432388630837264128,d,e],[6,b,c,a,f,18432388630846177160,d,e],[6,b,c,a,f,18432388630849847232,d,e]]
def K_144 : List ℕ := [6,b,c,a,f,18432388630850568192,d,e]
def S_144 : List (List ℕ) := [[6,b,c,a,f,18432388630850620620,d,e],[6,b,c,a,f,18432388630850633472,d,e],[6,b,c,a,f,a9,18441677528422547456,e],[6,b,c,a,f,a9,18441958921796059136,d],[6,b,c,a,f,a9,j,e],[6,b,c,a,f,a9,k,d],[6,b,c,a,f,a9,d3,e],[6,b,c,a,f,a9,c5,d],[6,b,c,a,f,a9,d,e],[6,b,c,a,f,a9,d,Y],[6,b,c,a,f,a9,d,U],[6,b,c,a,f,a9,d,y],[6,b,c,a,f,a9,Z,e],[6,b,c,a,f,a9,V,e],[6,b,c,a,f,a9,x,e],[6,b,c,a,f,18432388630853976063,d,e],[6,b,c,a,f,18432388849893965823,d,e],[6,b,c,a,f,18433233068665864143,d,e],[6,b,c,a,f,18437173778470272989,d,e],[6,b,c,a,f,f4,d,e],[6,b,c,a,f,18440833009002938346,d,e],[6,b,c,a,f,18441395967546425324,d,e],[6,b,c,a,f,18441677528422547456,18441958926089912302,e],[6,b,c,a,f,18441677528422547456,d,e],[6,b,c,a,f,18441677528422547456,e],[6,b,c,a,f,18441865175543753386,d,e],[6,b,c,a,f,18441902704967994572,d,e],[6,b,c,a,f,18441940234392235758,d,e],[6,b,c,a,f,18441957903887695616,d,e],[6,b,c,a,f,18441958634032136106,d,e],[6,b,c,a,f,18441958780061024204,d,e],[6,b,c,a,f,18441958921796059136,18441958926089912302,d],[6,b,c,a,f,18441958921796059136,d],[6,b,c,a,f,18441958921796059136,d,e],[6,b,c,a,f,18441958924659370666,d,e],[6,b,c,a,f,18441958925232032972,d,e],[6,b,c,a,f,18441958925804695278,d,e],[6,b,c,a,f,18441958926074314496,d,e],[6,b,c,a,f,18441958926085455786,d,e],[6,b,c,a,f,18441958926087684044,d,e],[6,b,c,a,f,18441958926089912302,d,e],[6,b,c,a,f,18442240474082181120,j,e],[6,b,c,a,f,18442240474082181120,k,d],[6,b,c,a,f,18442240474082181120,d,e],[6,b,c,a,f,18442240478124441600,d,e]]
def K_145 : List ℕ := [6,b,c,a,f,18442240478360371200,d,e]
def S_145 : List (List ℕ) := [[6,b,c,a,f,j,j,e],[6,b,c,a,f,j,f5,e],[6,b,c,a,f,j,a5,e],[6,b,c,a,f,j,k],[6,b,c,a,f,j,k,g],[6,b,c,a,f,j,k,d],[6,b,c,a,f,j,k,e],[6,b,c,a,f,j,g,e],[6,b,c,a,f,j,18445242875265067690,e],[6,b,c,a,f,j,d0,e],[6,b,c,a,f,j,18445843354642861260,e],[6,b,c,a,f,j,d1,e],[6,b,c,a,f,j,b1,e],[6,b,c,a,f,j,d,e],[6,b,c,a,f,j,p,e],[6,b,c,a,f,j,T,e],[6,b,c,a,f,j,R,e],[6,b,c,a,f,j,b2,e],[6,b,c,a,f,j,e2,e],[6,b,c,a,f,j,e],[6,b,c,a,f,j,e,e],[6,b,c,a,f,j,e,S],[6,b,c,a,f,j,e,q],[6,b,c,a,f,j,e,Q],[6,b,c,a,f,j,e,b3],[6,b,c,a,f,j,e,18446744073708503040],[6,b,c,a,f,j,e,e3],[6,b,c,a,f,j,e,l],[6,b,c,a,f,g2,d,e],[6,b,c,a,f,18442465603381939392,d,e],[6,b,c,a,f,18442505387664998400,d,e],[6,b,c,a,f,18442505391707320560,d,e],[6,b,c,a,f,18442505391943188480,d,e],[6,b,c,a,f,f5,d,e],[6,b,c,a,f,f5,e,l],[6,b,c,a,f,e4,d,e],[6,b,c,a,f,18442518586098515184,d,e],[6,b,c,a,f,18442520849547264000,d,e],[6,b,c,a,f,18442520853589524480,d,e],[6,b,c,a,f,18442520853825519360,d,e],[6,b,c,a,f,a5,d,e],[6,b,c,a,f,a5,d,y],[6,b,c,a,f,18442521541036015520,d,e],[6,b,c,a,f,18442521678474969024,d,e],[6,b,c,a,f,k,k,d]]
def K_146 : List ℕ := [6,b,c,a,f,k,f6,d]
def S_146 : List (List ℕ) := [[6,b,c,a,f,k,a4,d],[6,b,c,a,f,k,g,d],[6,b,c,a,f,k,18445336675919506090,d],[6,b,c,a,f,k,d0,d],[6,b,c,a,f,k,18445899635035524300,d],[6,b,c,a,f,k,d1,d],[6,b,c,a,f,k,b1,d],[6,b,c,a,f,k,d],[6,b,c,a,f,k,d,d],[6,b,c,a,f,k,d,p],[6,b,c,a,f,k,d,T],[6,b,c,a,f,k,d,R],[6,b,c,a,f,k,d,b2],[6,b,c,a,f,k,d,18446744009284976640],[6,b,c,a,f,k,d,e2],[6,b,c,a,f,k,d,e],[6,b,c,a,f,k,d,S],[6,b,c,a,f,k,d,q],[6,b,c,a,f,k,d,Q],[6,b,c,a,f,k,d,b3],[6,b,c,a,f,k,d,e3],[6,b,c,a,f,k,d,l],[6,b,c,a,f,18442521883202071200,d,e],[6,b,c,a,f,g3,d,e],[6,b,c,a,f,f6,d,e],[6,b,c,a,f,f6,d,l],[6,b,c,a,f,18442521884549511920,d,e],[6,b,c,a,f,e5,d,e],[6,b,c,a,f,a4,d,e],[6,b,c,a,f,a4,x,e],[6,b,c,a,f,18442521884628156320,d,e],[6,b,c,a,f,18442521884630253504,d,e],[6,b,c,a,f,18442521884633333760,d,e],[6,b,c,a,f,18442521884633395440,d,e],[6,b,c,a,f,18442521884633399040,d,e],[6,b,c,a,f,g,c4,e],[6,b,c,a,f,g,d2,d],[6,b,c,a,f,g,d3,e],[6,b,c,a,f,g,c5,d],[6,b,c,a,f,g,c6,e],[6,b,c,a,f,g,d,c7],[6,b,c,a,f,g,d,e],[6,b,c,a,f,g,d,c8],[6,b,c,a,f,g,d,Y],[6,b,c,a,f,g,d,U],[6,b,c,a,f,g,d,y]]
def K_147 : List ℕ := [6,b,c,a,f,g,c9,e]
def S_147 : List (List ℕ) := [[6,b,c,a,f,g,Z,e],[6,b,c,a,f,g,V,e],[6,b,c,a,f,g,x,e],[6,b,c,a,f,18442521884634382335,d,e],[6,b,c,a,f,18442521949057908735,d,e],[6,b,c,a,f,18443366322448629747,d,e],[6,b,c,a,f,18443929280992116725,d,e],[6,b,c,a,f,18444773718807347192,d,e],[6,b,c,a,f,c4,d0,e],[6,b,c,a,f,c4,d,e],[6,b,c,a,f,c4,e],[6,b,c,a,f,18445242875265067690,d,e],[6,b,c,a,f,18445320141726740720,d,e],[6,b,c,a,f,18445331179792694010,d,e],[6,b,c,a,f,18445335603609009920,d,e],[6,b,c,a,f,18445336333753450410,d,e],[6,b,c,a,f,18445336634401161200,d,e],[6,b,c,a,f,d2,d0,d],[6,b,c,a,f,d2,d],[6,b,c,a,f,d2,d,e],[6,b,c,a,f,18445336675919506090,d,e],[6,b,c,a,f,18445336677098516720,d,e],[6,b,c,a,f,18445336677266946810,d,e],[6,b,c,a,f,18445336677334449920,d,e],[6,b,c,a,f,18445336677345591210,d,e],[6,b,c,a,f,18445336677350178800,d,e],[6,b,c,a,f,d0,d,e],[6,b,c,a,f,d3,d1,e],[6,b,c,a,f,d3,d,e],[6,b,c,a,f,d3,e],[6,b,c,a,f,18445843354642861260,d,e],[6,b,c,a,f,18445883091680293104,d,e],[6,b,c,a,f,18445896337359437052,d,e],[6,b,c,a,f,18445898553562562304,d,e],[6,b,c,a,f,18445899429735890892,d,e],[6,b,c,a,f,18445899584354713584,d,e],[6,b,c,a,f,c5,d1,d],[6,b,c,a,f,c5,d],[6,b,c,a,f,c5,d,e],[6,b,c,a,f,18445899635035524300,d,e],[6,b,c,a,f,18445899635641872624,d,e],[6,b,c,a,f,18445899635843988732,d,e]]
def K_148 : List ℕ := [6,b,c,a,f,18445899635877805824,d,e]
def S_148 : List (List ℕ) := [[6,b,c,a,f,18445899635891175372,d,e],[6,b,c,a,f,18445899635893534704,d,e],[6,b,c,a,f,d1,d,e],[6,b,c,a,f,18446462594437808126,d,e],[6,b,c,a,f,b1,d,e],[6,b,c,a,f,b1,d,Y],[6,b,c,a,f,b1,d,U],[6,b,c,a,f,b1,d,y],[6,b,c,a,f,b1,Z,e],[6,b,c,a,f,b1,V,e],[6,b,c,a,f,b1,x,e],[6,b,c,a,f,18446462598749552640,d,e],[6,b,c,a,f,18446462598985482240,d,e],[6,b,c,a,f,18446462599591821312,d,e],[6,b,c,a,f,18446462600164474880,d,e],[6,b,c,a,f,18446462601023455232,d,e],[6,b,c,a,f,18446462601023455232,d,Y],[6,b,c,a,f,18446462601427681280,d,e],[6,b,c,a,f,18446462601584967680,d,e],[6,b,c,a,f,18446462601596108800,d,e],[6,b,c,a,f,18446462601596108800,p,e],[6,b,c,a,f,18446462601966649344,d,e],[6,b,c,a,f,18446462602155393024,d,e],[6,b,c,a,f,i1,d,e],[6,b,c,a,f,i1,d,U],[6,b,c,a,f,i1,T,e],[6,b,c,a,f,i1,e,l],[6,b,c,a,f,i1,e,18446744073709538508],[6,b,c,a,f,i1,q,l],[6,b,c,a,f,i4,d,e],[6,b,c,a,f,i4,e],[6,b,c,a,f,i4,e,S],[6,b,c,a,f,i4,e,q],[6,b,c,a,f,i4,e,18446744073423220462],[6,b,c,a,f,18446462602759372800,d,e],[6,b,c,a,f,18446462602775101440,d,e],[6,b,c,a,f,18446462602775101440,d,y],[6,b,c,a,f,18446462602775101440,p,e],[6,b,c,a,f,18446462602943528960,d,e],[6,b,c,a,f,18446462602977214464,d,e],[6,b,c,a,f,18446462602977214464,e],[6,b,c,a,f,18446462602977214464,e,q],[6,b,c,a,f,18446462602977214464,e,Q],[6,b,c,a,f,18446462602977214464,e,18446744073659022588],[6,b,c,a,f,18446462603011031040,d,e]]
def K_149 : List ℕ := [6,b,c,a,f,18446462603011031040,e,l]
def S_149 : List (List ℕ) := [[6,b,c,a,f,18446462603022172160,d,e],[6,b,c,a,f,18446462603024400384,d,e],[6,b,c,a,f,c6,d,e],[6,b,c,a,f,c6,e],[6,b,c,a,f,c6,e,Q],[6,b,c,a,f,c6,e,b3],[6,b,c,a,f,c6,e,e3],[6,b,c,a,f,d,d,e],[6,b,c,a,f,d,d,Y],[6,b,c,a,f,d,d,U],[6,b,c,a,f,d,d,y],[6,b,c,a,f,d,18446462603027742975,e],[6,b,c,a,f,d,18446462603027746575,e],[6,b,c,a,f,d,18446462603027755827,e],[6,b,c,a,f,d,18446462603027764565,e],[6,b,c,a,f,d,18446462603027786410,e],[6,b,c,a,f,d,18446462603027795148,e],[6,b,c,a,f,d,18446462603027804400,e],[6,b,c,a,f,d,18446462603027808000,e],[6,b,c,a,f,d,18446462603027808255,e],[6,b,c,a,f,d,c9,e],[6,b,c,a,f,d,18446462822071074867,e],[6,b,c,a,f,d,18446462968099962965,e],[6,b,c,a,f,d,18446463333172183210,e],[6,b,c,a,f,d,18446463479201071308,e],[6,b,c,a,f,d,18446463633819894000,e],[6,b,c,a,f,d,18446463693949501440,e],[6,b,c,a,f,d,18446463693966213375,e],[6,b,c,a,f,d,18446463698244403200,e],[6,b,c,a,f,d,18446463698244403455,e],[6,b,c,a,f,d,18446463698244468735,e],[6,b,c,a,f,d,18446465914447528707,e],[6,b,c,a,f,d,18446468122060719365,e],[6,b,c,a,f,d,18446473641093696010,e],[6,b,c,a,f,d,18446475848706886668,e],[6,b,c,a,f,d,18446479095702163200,e],[6,b,c,a,f,d,18446479155831767040,e],[6,b,c,a,f,d,18446479156084412175,e],[6,b,c,a,f,d,18446479160126668800,e],[6,b,c,a,f,d,18446479160126672655,e],[6,b,c,a,f,d,18446479160126734335,e],[6,b,c,a,f,d,18446480190918823935,e],[6,b,c,a,f,d,18446481367739863313,e],[6,b,c,a,f,d,18446500132451983906,e],[6,b,c,a,f,d,18446515585744318512,e],[6,b,c,a,f,d,18446518678120772352,e]]
def K_150 : List ℕ := [6,b,c,a,f,d,18446518892869189632,e]
def S_150 : List (List ℕ) := [[6,b,c,a,f,d,18446518893728183091,e],[6,b,c,a,f,d,18446518897164091392,e],[6,b,c,a,f,d,18446518897164104499,e],[6,b,c,a,f,d,18446518897164156927,e],[6,b,c,a,f,d,18446519773337433087,e],[6,b,c,a,f,d,18446532142843248447,e],[6,b,c,a,f,d,18446537661876225092,e],[6,b,c,a,f,d,18446550907555369040,e],[6,b,c,a,f,d,18446556061516125440,e],[6,b,c,a,f,d,18446556422293422080,e],[6,b,c,a,f,d,18446556423725077845,e],[6,b,c,a,f,d,18446556426588323840,e],[6,b,c,a,f,d,18446556426588345685,e],[6,b,c,a,f,d,18446556426588389375,e],[6,b,c,a,f,d,18446557156732786175,e],[6,b,c,a,f,d,18446567464654298975,e],[6,b,c,a,f,d,18446593956012586871,e],[6,b,c,a,f,d,18446603890271944832,e],[6,b,c,a,f,d,18446612136609155072,e],[6,b,c,a,f,d,18446612716429770752,e],[6,b,c,a,f,d,18446612718720419976,e],[6,b,c,a,f,d,18446612720724672512,e],[6,b,c,a,f,d,Z,e],[6,b,c,a,f,d,Z,Y],[6,b,c,a,f,d,18446638524888227840,e],[6,b,c,a,f,d,18446639207788052480,e],[6,b,c,a,f,d,18446639210482933920,e],[6,b,c,a,f,d,18446639212082954240,e],[6,b,c,a,f,d,18446639212082995360,e],[6,b,c,a,f,d,18446648042535757992,e],[6,b,c,a,f,d,18446649515709562880,e],[6,b,c,a,f,d,18446649518561733120,e],[6,b,c,a,f,d,18446649520004464640,e],[6,b,c,a,f,d,18446649520004508160,e],[6,b,c,a,f,d,18446650104120060552,e],[6,b,c,a,f,d,18446650207199275680,e],[6,b,c,a,f,d,i3,e],[6,b,c,a,f,d,i3,S],[6,b,c,a,f,d,i3,l],[6,b,c,a,f,d,i3,18446744073709529770],[6,b,c,a,f,d,18446650248717314730,e],[6,b,c,a,f,d,18446650249289959560,e],[6,b,c,a,f,d,18446650249862621866,e],[6,b,c,a,f,d,18446650249896304800,e],[6,b,c,a,f,d,18446650250064734890,e],[6,b,c,a,f,d,18446650250132236800,e],[6,b,c,a,f,d,18446650250143378090,e],[6,b,c,a,f,d,V,e]]
def K_151 : List ℕ := [6,b,c,a,f,d,18446650250148939912,e]
def S_151 : List (List ℕ) := [[6,b,c,a,f,d,18446650250148946080,e],[6,b,c,a,f,d,18446650250148948480,e],[6,b,c,a,f,d,p,i5],[6,b,c,a,f,d,p,18446738550381608960],[6,b,c,a,f,d,p,e],[6,b,c,a,f,d,p,Y],[6,b,c,a,f,d,p,U],[6,b,c,a,f,d,p,18446744072850540680],[6,b,c,a,f,d,p,y],[6,b,c,a,f,d,18446650250148970495,e],[6,b,c,a,f,d,18446650615221168895,e],[6,b,c,a,f,d,18446655769181925295,e],[6,b,c,a,f,d,18446669014861069243,e],[6,b,c,a,f,d,18446673709260324864,e],[6,b,c,a,f,d,18446674529599094784,e],[6,b,c,a,f,d,18446674532832952512,e],[6,b,c,a,f,d,h6,e],[6,b,c,a,f,d,18446674533894045888,e],[6,b,c,a,f,d,18446683364346808520,e],[6,b,c,a,f,d,18446686899104907264,e],[6,b,c,a,f,d,18446686902527511552,e],[6,b,c,a,f,d,18446686903399809024,e],[6,b,c,a,f,d,18446686903399861248,e],[6,b,c,a,f,d,18446687487515413640,e],[6,b,c,a,f,d,18446687728033582272,e],[6,b,c,a,f,d,18446687775278235648,e],[6,b,c,a,f,d,18446687775278235648,q],[6,b,c,a,f,d,18446687778141538440,e],[6,b,c,a,f,d,18446687778714209484,e],[6,b,c,a,f,d,18446687779286863052,e],[6,b,c,a,f,d,18446687779320545472,e],[6,b,c,a,f,d,18446687779522661580,e],[6,b,c,a,f,d,18446687779556477952,e],[6,b,c,a,f,d,18446687779569847500,e],[6,b,c,a,f,d,18446687779573137408,e],[6,b,c,a,f,d,18446687779573137408,q],[6,b,c,a,f,d,18446687779573172360,e],[6,b,c,a,f,d,18446687779573186752,e],[6,b,c,a,f,d,18446687779573189632,e],[6,b,c,a,f,d,T,i5],[6,b,c,a,f,d,T,e],[6,b,c,a,f,d,T,Y],[6,b,c,a,f,d,T,U],[6,b,c,a,f,d,T,y],[6,b,c,a,f,d,18446687779573202943,e],[6,b,c,a,f,d,18446687998616521983,e],[6,b,c,a,f,d,18446691090992975823,e],[6,b,c,a,f,d,18446706544285310429,e]]
def K_152 : List ℕ := [6,b,c,a,f,d,18446709855705096416,e]
def S_152 : List (List ℕ) := [[6,b,c,a,f,d,18446720893771049706,e],[6,b,c,a,f,d,18446723101384240364,e],[6,b,c,a,f,d,18446724286795214336,e],[6,b,c,a,f,d,18446725016939654826,e],[6,b,c,a,f,d,18446725162968542924,e],[6,b,c,a,f,d,i5],[6,b,c,a,f,d,i5,18446725308997431022],[6,b,c,a,f,d,i5,e],[6,b,c,a,f,d,18446725307565779626,e],[6,b,c,a,f,d,18446725308138441932,e],[6,b,c,a,f,d,18446725308711104238,e],[6,b,c,a,f,d,18446725308997369856,e],[6,b,c,a,f,d,18446725308997413546,e],[6,b,c,a,f,d,18446725308997422284,e],[6,b,c,a,f,d,18446725308997431022,e],[6,b,c,a,f,d,18446726481523507200,e],[6,b,c,a,f,d,18446726485550100480,e],[6,b,c,a,f,d,18446726485818408960,e],[6,b,c,a,f,d,18446726485818470400,e],[6,b,c,a,f,d,18446727173013237920,e],[6,b,c,a,f,d,18446727310452191424,e],[6,b,c,a,f,d,18446727512315658240,e],[6,b,c,a,f,d,18446727512315658240,q],[6,b,c,a,f,d,18446727515178967200,e],[6,b,c,a,f,d,18446727515751628992,e],[6,b,c,a,f,d,18446727516357980400,e],[6,b,c,a,f,d,18446727516526407920,e],[6,b,c,a,f,d,18446727516560093424,e],[6,b,c,a,f,d,18446727516593909760,e],[6,b,c,a,f,d,18446727516609638640,e],[6,b,c,a,f,d,x,e],[6,b,c,a,f,d,x,q],[6,b,c,a,f,d,18446727516610601120,e],[6,b,c,a,f,d,18446727516610609344,e],[6,b,c,a,f,d,18446727516610621440,e],[6,b,c,a,f,d,R,18446738550381608960],[6,b,c,a,f,d,R,c7],[6,b,c,a,f,d,R,e],[6,b,c,a,f,d,R,Y],[6,b,c,a,f,d,R,U],[6,b,c,a,f,d,R,y],[6,b,c,a,f,d,18446727516610625535,e],[6,b,c,a,f,d,18446727581035131135,e],[6,b,c,a,f,d,18446730828030407667,e],[6,b,c,a,f,d,18446733035643598325,e],[6,b,c,a,f,d,18446736347063384312,e]]
def K_153 : List ℕ := [6,b,c,a,f,d,18446737480934750720,e]
def S_153 : List (List ℕ) := [[6,b,c,a,f,d,18446738211079191210,e],[6,b,c,a,f,d,18446738511726902000,e],[6,b,c,a,f,d,18446738550381608960],[6,b,c,a,f,d,18446738550381608960,18446738554676574970],[6,b,c,a,f,d,18446738550381608960,e],[6,b,c,a,f,d,18446738553244920490,e],[6,b,c,a,f,d,18446738554423931120,e],[6,b,c,a,f,d,18446738554592361210,e],[6,b,c,a,f,d,c1,e],[6,b,c,a,f,d,18446738554676554410,e],[6,b,c,a,f,d,18446738554676572400,e],[6,b,c,a,f,d,18446738554676574970,e],[6,b,c,a,f,d,18446739679958006784,e],[6,b,c,a,f,d,18446740556131335372,e],[6,b,c,a,f,d,18446740710750158064,e],[6,b,c,a,f,d,18446740757994799104,e],[6,b,c,a,f,d,18446740761430772940,e],[6,b,c,a,f,d,18446740762037121264,e],[6,b,c,a,f,d,18446740762239237372,e],[6,b,c,a,f,d,18446740762289700864,e],[6,b,c,a,f,d,18446740762289753292,e],[6,b,c,a,f,d,18446740762289762544,e],[6,b,c,a,f,d,18446740762289765628,e],[6,b,c,a,f,d,18446742969902956286,e],[6,b,c,a,f,d,18446742974197923840,e],[6,b,c,a,f,d,18446742974197923840,l],[6,b,c,a,f,d,18446742977061235200,e],[6,b,c,a,f,d,18446742977633897472,e],[6,b,c,a,f,d,18446742978240245760,e],[6,b,c,a,f,d,18446742978476179200,e],[6,b,c,a,f,d,18446742978487320320,e],[6,b,c,a,f,d,18446742978489548544,e],[6,b,c,a,f,d,18446742978491907840,e],[6,b,c,a,f,d,18446742978492825600,e],[6,b,c,a,f,d,18446742978492869120,e],[6,b,c,a,f,d,18446742978492877824,e],[6,b,c,a,f,d,18446742978492887040,e],[6,b,c,a,f,d,b2,c7],[6,b,c,a,f,d,b2,e],[6,b,c,a,f,d,b2,Y],[6,b,c,a,f,d,b2,U],[6,b,c,a,f,d,b2,y],[6,b,c,a,f,d,18446742978492891135,e],[6,b,c,a,f,d,18446743042917400335,e],[6,b,c,a,f,d,18446743197536223027,e],[6,b,c,a,f,d,18446743343565111125,e]]
def K_154 : List ℕ := [6,b,c,a,f,d,18446743562608443272,e]
def S_154 : List (List ℕ) := [[6,b,c,a,f,d,18446743665687658400,e],[6,b,c,a,f,d,18446743704342364160,e],[6,b,c,a,f,d,18446743707205675690,e],[6,b,c,a,f,d,18446743708620619520,e],[6,b,c,a,f,d,18446743708631760810,e],[6,b,c,a,f,d,18446743708637265920,e],[6,b,c,a,f,d,18446743708637309610,e],[6,b,c,a,f,d,18446743708637331200,e],[6,b,c,a,f,d,18446743708637331370,e],[6,b,c,a,f,d,18446743803126611904,e],[6,b,c,a,f,d,18446743850371252224,e],[6,b,c,a,f,d,18446743853807226060,e],[6,b,c,a,f,d,18446743854649507584,e],[6,b,c,a,f,d,18446743854662877132,e],[6,b,c,a,f,d,18446743854666153984,e],[6,b,c,a,f,d,18446743854666206412,e],[6,b,c,a,f,d,18446743854666219264,e],[6,b,c,a,f,d,18446743854666219468,e],[6,b,c,a,f,d,18446744000695107566,e],[6,b,c,a,f,d,c7],[6,b,c,a,f,d,c7,e2],[6,b,c,a,f,d,c7,e],[6,b,c,a,f,d,18446744009032397040,e],[6,b,c,a,f,d,18446744009268330240,e],[6,b,c,a,f,d,18446744009284059120,e],[6,b,c,a,f,d,18446744009284976640,e],[6,b,c,a,f,d,18446744009285038320,e],[6,b,c,a,f,d,18446744009285041920,e],[6,b,c,a,f,d,e2,e],[6,b,c,a,f,d,18446744052234715130,e],[6,b,c,a,f,d,18446744060824649724,e],[6,b,c,a,f,d,e],[6,b,c,a,f,d,e,e],[6,b,c,a,f,d,e,18446744069414584575],[6,b,c,a,f,d,e,18446744069414588175],[6,b,c,a,f,d,e,18446744069414597427],[6,b,c,a,f,d,e,18446744069414606165],[6,b,c,a,f,d,e,18446744069414628010],[6,b,c,a,f,d,e,18446744069414636748],[6,b,c,a,f,d,e,18446744069414646000],[6,b,c,a,f,d,e,18446744069414649600],[6,b,c,a,f,d,e,18446744069414649855],[6,b,c,a,f,d,e,c8],[6,b,c,a,f,d,e,18446744069417926707],[6,b,c,a,f,d,e,18446744069420154965]]
def K_155 : List ℕ := [6,b,c,a,f,d,e,18446744069425725610]
def S_155 : List (List ℕ) := [[6,b,c,a,f,d,e,18446744069427953868],[6,b,c,a,f,d,e,18446744069430313200],[6,b,c,a,f,d,e,18446744069431296000],[6,b,c,a,f,d,e,18446744069431296255],[6,b,c,a,f,d,e,18446744069431361535],[6,b,c,a,f,d,e,18446744069465113347],[6,b,c,a,f,d,e,18446744069498799365],[6,b,c,a,f,d,e,18446744069583014410],[6,b,c,a,f,d,e,18446744069616700428],[6,b,c,a,f,d,e,18446744069666246400],[6,b,c,a,f,d,e,18446744069667225600],[6,b,c,a,f,d,e,18446744069667229455],[6,b,c,a,f,d,e,18446744069667291135],[6,b,c,a,f,d,e,18446744069682958335],[6,b,c,a,f,d,e,18446744069700915473],[6,b,c,a,f,d,e,18446744069987246626],[6,b,c,a,f,d,e,18446744070223048752],[6,b,c,a,f,d,e,18446744070270235392],[6,b,c,a,f,d,e,18446744070273564672],[6,b,c,a,f,d,e,18446744070273577779],[6,b,c,a,f,d,e,18446744070273630207],[6,b,c,a,f,d,e,18446744070286947327],[6,b,c,a,f,d,e,18446744070475693887],[6,b,c,a,f,d,e,18446744070559908932],[6,b,c,a,f,d,e,18446744070762025040],[6,b,c,a,f,d,e,18446744070840669440],[6,b,c,a,f,d,e,18446744070846218240],[6,b,c,a,f,d,e,18446744070846240085],[6,b,c,a,f,d,e,18446744070846283775],[6,b,c,a,f,d,e,18446744070857381375],[6,b,c,a,f,d,e,18446744071014670175],[6,b,c,a,f,d,e,18446744071418902391],[6,b,c,a,f,d,e,18446744071570489472],[6,b,c,a,f,d,e,18446744071696320512],[6,b,c,a,f,d,e,18446744071705198592],[6,b,c,a,f,d,e,Y],[6,b,c,a,f,d,e,18446744072098979840],[6,b,c,a,f,d,e,h7],[6,b,c,a,f,d,e,18446744072109465760],[6,b,c,a,f,d,e,18446744072244209832],[6,b,c,a,f,d,e,18446744072266711040],[6,b,c,a,f,d,e,18446744072266754560],[6,b,c,a,f,d,e,18446744072275667592],[6,b,c,a,f,d,e,18446744072277240480],[6,b,c,a,f,d,e,18446744072277852160],[6,b,c,a,f,d,e,18446744072277887112],[6,b,c,a,f,d,e,18446744072277893280],[6,b,c,a,f,d,e,18446744072277895680]]
def K_156 : List ℕ := [6,b,c,a,f,d,e,S]
def S_156 : List (List ℕ) := [[6,b,c,a,f,d,e,18446744072277917695],[6,b,c,a,f,d,e,18446744072283466495],[6,b,c,a,f,d,e,18446744072362110895],[6,b,c,a,f,d,e,18446744072564227003],[6,b,c,a,f,d,e,18446744072635858944],[6,b,c,a,f,d,e,18446744072648392704],[6,b,c,a,f,d,e,18446744072648442048],[6,b,c,a,f,d,e,18446744072783186120],[6,b,c,a,f,d,e,18446744072837136384],[6,b,c,a,f,d,e,18446744072837188608],[6,b,c,a,f,d,e,18446744072846101640],[6,b,c,a,f,d,e,18446744072849771712],[6,b,c,a,f,d,e,U],[6,b,c,a,f,d,e,18446744072850540680],[6,b,c,a,f,d,e,18446744072850555072],[6,b,c,a,f,d,e,18446744072850557952],[6,b,c,a,f,d,e,q],[6,b,c,a,f,d,e,18446744072850571263],[6,b,c,a,f,d,e,18446744072853900543],[6,b,c,a,f,d,e,18446744072901087183],[6,b,c,a,f,d,e,18446744073136889309],[6,b,c,a,f,d,e,18446744073187418336],[6,b,c,a,f,d,e,18446744073355848426],[6,b,c,a,f,d,e,18446744073389534444],[6,b,c,a,f,d,e,18446744073407622656],[6,b,c,a,f,d,e,18446744073418763946],[6,b,c,a,f,d,e,18446744073420992204],[6,b,c,a,f,d,e,18446744073423159296],[6,b,c,a,f,d,e,18446744073423202986],[6,b,c,a,f,d,e,18446744073423211724],[6,b,c,a,f,d,e,18446744073423220462],[6,b,c,a,f,d,e,18446744073441116160],[6,b,c,a,f,d,e,18446744073441177600],[6,b,c,a,f,d,e,18446744073451663520],[6,b,c,a,f,d,e,18446744073453760704],[6,b,c,a,f,d,e,y],[6,b,c,a,f,d,e,18446744073456885920],[6,b,c,a,f,d,e,18446744073456894144],[6,b,c,a,f,d,e,18446744073456906240],[6,b,c,a,f,d,e,Q],[6,b,c,a,f,d,e,18446744073456910335],[6,b,c,a,f,d,e,18446744073457889535],[6,b,c,a,f,d,e,18446744073507435507],[6,b,c,a,f,d,e,18446744073541121525],[6,b,c,a,f,d,e,18446744073591650552],[6,b,c,a,f,d,e,18446744073608952320],[6,b,c,a,f,d,e,18446744073620093610],[6,b,c,a,f,d,e,18446744073624681200]]
def K_157 : List ℕ := [6,b,c,a,f,d,e,18446744073625272320]
def S_157 : List (List ℕ) := [[6,b,c,a,f,d,e,18446744073625316010],[6,b,c,a,f,d,e,18446744073625334000],[6,b,c,a,f,d,e,18446744073625336570],[6,b,c,a,f,d,e,18446744073642507264],[6,b,c,a,f,d,e,18446744073655876812],[6,b,c,a,f,d,e,18446744073658236144],[6,b,c,a,f,d,e,c0],[6,b,c,a,f,d,e,18446744073659010252],[6,b,c,a,f,d,e,18446744073659019504],[6,b,c,a,f,d,e,18446744073659022588],[6,b,c,a,f,d,e,18446744073692708606],[6,b,c,a,f,d,e,18446744073692774400],[6,b,c,a,f,d,e,18446744073692817920],[6,b,c,a,f,d,e,18446744073692826624],[6,b,c,a,f,d,e,18446744073692835840],[6,b,c,a,f,d,e,b3],[6,b,c,a,f,d,e,18446744073692839935],[6,b,c,a,f,d,e,18446744073693822735],[6,b,c,a,f,d,e,18446744073696182067],[6,b,c,a,f,d,e,18446744073698410325],[6,b,c,a,f,d,e,18446744073701752712],[6,b,c,a,f,d,e,18446744073703325600],[6,b,c,a,f,d,e,18446744073703915520],[6,b,c,a,f,d,e,18446744073703959210],[6,b,c,a,f,d,e,18446744073703980800],[6,b,c,a,f,d,e,18446744073703980970],[6,b,c,a,f,d,e,18446744073705422784],[6,b,c,a,f,d,e,18446744073706143744],[6,b,c,a,f,d,e,18446744073706196172],[6,b,c,a,f,d,e,18446744073706209024],[6,b,c,a,f,d,e,18446744073706209228],[6,b,c,a,f,d,e,18446744073708437486],[6,b,c,a,f,d,e,18446744073708503040],[6,b,c,a,f,d,e,18446744073708564720],[6,b,c,a,f,d,e,18446744073708568320],[6,b,c,a,f,d,e,e3],[6,b,c,a,f,d,e,18446744073709223930],[6,b,c,a,f,d,e,18446744073709355004],[6,b,c,a,f,d,e,l],[6,b,c,a,f,d,e,18446744073709486335],[6,b,c,a,f,d,e,18446744073709489935],[6,b,c,a,f,d,e,18446744073709499187],[6,b,c,a,f,d,e,18446744073709507925],[6,b,c,a,f,d,e,18446744073709521032],[6,b,c,a,f,d,e,18446744073709527200],[6,b,c,a,f,d,e,18446744073709529600],[6,b,c,a,f,d,e,18446744073709529770],[6,b,c,a,f,d,e,18446744073709535424]]
def K_158 : List ℕ := [6,b,c,a,f,d,e,18446744073709538304]
def S_158 : List (List ℕ) := [[6,b,c,a,f,d,e,18446744073709538508],[6,b,c,a,f,d,e,18446744073709547246],[6,b,c,a,f,d,e,18446744073709547520],[6,b,c,a,f,d,e,18446744073709547760],[6,b,c,a,f,d,e,18446744073709550330],[6,b,c,a,f,d,e,18446744073709550844],[6,b,c,a,f,d,e,18446744073709551360],[6,b,c,a,f,d,e,18446744073709551530],[6,b,c,a,f,d,e,18446744073709551564],[6,b,c,a,f,d,e,18446744073709551600],[6,b,c,a,f,d,e,18446744073709551615],[6,b,c,a,f,d,18446744069414649855,l],[6,b,c,a,f,d,c8],[6,b,c,a,f,d,18446744069431296000],[6,b,c,a,f,d,18446744069431296255,b3],[6,b,c,a,f,d,18446744069431296255,l],[6,b,c,a,f,d,18446744069498799365],[6,b,c,a,f,d,18446744069616700428],[6,b,c,a,f,d,18446744069667229455,q],[6,b,c,a,f,d,18446744069667229455,Q],[6,b,c,a,f,d,18446744069700915473],[6,b,c,a,f,d,18446744070273577779,q],[6,b,c,a,f,d,18446744070846218240],[6,b,c,a,f,d,18446744070846240085,S],[6,b,c,a,f,d,18446744070846240085,l],[6,b,c,a,f,d,18446744071570489472],[6,b,c,a,f,d,18446744071696320512],[6,b,c,a,f,d,18446744071705198592],[6,b,c,a,f,d,Y],[6,b,c,a,f,d,Y,Y],[6,b,c,a,f,d,Y,S],[6,b,c,a,f,d,Y,q],[6,b,c,a,f,d,Y,Q],[6,b,c,a,f,d,Y,18446744073591650552]]
def K_159 : List ℕ := [6,b,c,a,f,d,Y,b3]
def S_159 : List (List ℕ) := [[6,b,c,a,f,d,Y,18446744073701752712],[6,b,c,a,f,d,Y,l],[6,b,c,a,f,d,Y,18446744073709521032],[6,b,c,a,f,d,h7],[6,b,c,a,f,d,18446744072109465760,q],[6,b,c,a,f,d,18446744072109465760,l],[6,b,c,a,f,d,18446744072266754560,q],[6,b,c,a,f,d,18446744072277852160,q],[6,b,c,a,f,d,18446744072277852160,Q],[6,b,c,a,f,d,S,18446744072648442048],[6,b,c,a,f,d,S,18446744072837188608],[6,b,c,a,f,d,S,U],[6,b,c,a,f,d,S,q],[6,b,c,a,f,d,S,y],[6,b,c,a,f,d,18446744072648392704],[6,b,c,a,f,d,18446744072648442048,l],[6,b,c,a,f,d,18446744072837136384],[6,b,c,a,f,d,18446744072837188608,l],[6,b,c,a,f,d,U],[6,b,c,a,f,d,U,U],[6,b,c,a,f,d,U,q],[6,b,c,a,f,d,U,18446744073423202986],[6,b,c,a,f,d,U,Q],[6,b,c,a,f,d,U,18446744073659019504],[6,b,c,a,f,d,U,b3],[6,b,c,a,f,d,U,18446744073706209024],[6,b,c,a,f,d,U,l],[6,b,c,a,f,d,18446744072850540680],[6,b,c,a,f,d,q,y],[6,b,c,a,f,d,q,18446744073692774400],[6,b,c,a,f,d,q,l],[6,b,c,a,f,d,q,18446744073709529770],[6,b,c,a,f,d,18446744073441116160],[6,b,c,a,f,d,18446744073441177600,l],[6,b,c,a,f,d,y],[6,b,c,a,f,d,y,y],[6,b,c,a,f,d,y,Q],[6,b,c,a,f,d,y,18446744073625316010]]
def K_160 : List ℕ := [6,b,c,a,f,d,y,18446744073659010252]
def S_160 : List (List ℕ) := [[6,b,c,a,f,d,y,b3],[6,b,c,a,f,d,y,18446744073708568320],[6,b,c,a,f,d,y,l],[6,b,c,a,f,d,Q,18446744073692774400],[6,b,c,a,f,d,Q,l],[6,b,c,a,f,d,c0],[6,b,c,a,f,d,18446744073659022588,l],[6,b,c,a,f,18446462603027808255,e,l],[6,b,c,a,f,c9,e],[6,b,c,a,f,18446463698244403200,e],[6,b,c,a,f,18446463698244403455,b2,e],[6,b,c,a,f,18446463698244403455,e,l],[6,b,c,a,f,18446465914447528707,e],[6,b,c,a,f,18446473641093696010,e],[6,b,c,a,f,18446479160126672655,p,e],[6,b,c,a,f,18446479160126672655,R,e],[6,b,c,a,f,18446481367739863313,e],[6,b,c,a,f,18446518897164091392,e],[6,b,c,a,f,18446518897164104499,T,e],[6,b,c,a,f,18446518897164104499,e,l],[6,b,c,a,f,18446556426588345685,p,e],[6,b,c,a,f,18446603890271944832,e],[6,b,c,a,f,18446612136609155072,e],[6,b,c,a,f,18446612716429770752,Z,e],[6,b,c,a,f,18446612720724672512,e],[6,b,c,a,f,Z,Z,e],[6,b,c,a,f,Z,p,e],[6,b,c,a,f,Z,T,e],[6,b,c,a,f,Z,R,e],[6,b,c,a,f,Z,18446736347063384312,e],[6,b,c,a,f,Z,b2,e],[6,b,c,a,f,Z,18446743562608443272,e],[6,b,c,a,f,Z,e]]
def K_161 : List ℕ := [6,b,c,a,f,Z,e,e]
def S_161 : List (List ℕ) := [[6,b,c,a,f,Z,e,Y],[6,b,c,a,f,Z,e,S],[6,b,c,a,f,Z,e,q],[6,b,c,a,f,Z,e,Q],[6,b,c,a,f,Z,e,b3],[6,b,c,a,f,Z,e,l],[6,b,c,a,f,Z,e,18446744073709521032],[6,b,c,a,f,Z,Y],[6,b,c,a,f,18446639212082954240,e],[6,b,c,a,f,18446639212082995360,T,e],[6,b,c,a,f,18446639212082995360,e,l],[6,b,c,a,f,18446649520004464640,e],[6,b,c,a,f,18446649520004508160,T,e],[6,b,c,a,f,18446649520004508160,e,l],[6,b,c,a,f,i3,V,e],[6,b,c,a,f,i3,p,l],[6,b,c,a,f,V,V,e],[6,b,c,a,f,V,p,e],[6,b,c,a,f,V,T,e],[6,b,c,a,f,V,18446725308997422284,e],[6,b,c,a,f,V,R,e],[6,b,c,a,f,V,18446738554676572400,e],[6,b,c,a,f,V,b2,e],[6,b,c,a,f,V,18446743708637331200,e],[6,b,c,a,f,V,e],[6,b,c,a,f,V,e,e],[6,b,c,a,f,V,e,S],[6,b,c,a,f,V,e,q],[6,b,c,a,f,V,e,Q],[6,b,c,a,f,V,e,b3],[6,b,c,a,f,V,e,l],[6,b,c,a,f,18446650250148939912,e],[6,b,c,a,f,18446650250148939912,e,q],[6,b,c,a,f,p,18446674533894045888,e],[6,b,c,a,f,p,18446686903399861248,e],[6,b,c,a,f,p,18446687779573137408,e],[6,b,c,a,f,p,T,e],[6,b,c,a,f,p,x,e],[6,b,c,a,f,p,18446742978492825600,e],[6,b,c,a,f,p,e,18446744072277852160],[6,b,c,a,f,p,e,y]]
def K_162 : List ℕ := [6,b,c,a,f,p,e,l]
def S_162 : List (List ℕ) := [[6,b,c,a,f,p,e,18446744073709538508],[6,b,c,a,f,p,q,l],[6,b,c,a,f,p,y],[6,b,c,a,f,p,Q,l],[6,b,c,a,f,h6,e],[6,b,c,a,f,18446674533894045888,e,l],[6,b,c,a,f,18446687779573137408,R,e],[6,b,c,a,f,T,x,e],[6,b,c,a,f,18446726485818408960,e],[6,b,c,a,f,18446726485818470400,e,l],[6,b,c,a,f,18446727512315658240,x,e],[6,b,c,a,f,x,x,e],[6,b,c,a,f,x,R,e],[6,b,c,a,f,x,18446738554676554410,e],[6,b,c,a,f,x,18446740762289753292,e],[6,b,c,a,f,x,b2,e],[6,b,c,a,f,x,18446744009285041920,e],[6,b,c,a,f,x,e],[6,b,c,a,f,x,e,e],[6,b,c,a,f,x,e,S],[6,b,c,a,f,x,e,q],[6,b,c,a,f,x,e,Q],[6,b,c,a,f,x,e,b3],[6,b,c,a,f,x,e,l],[6,b,c,a,f,x,q],[6,b,c,a,f,x,Q],[6,b,c,a,f,R,18446742978492825600,e],[6,b,c,a,f,R,e,l],[6,b,c,a,f,R,q,l],[6,b,c,a,f,R,y],[6,b,c,a,f,R,Q,l],[6,b,c,a,f,c1,e],[6,b,c,a,f,18446738554676574970,e,l],[6,b,c,a,18374966859418304307,d,e],[6,b,c,a,18374966859418304307,d,e,q]]
def K_163 : List ℕ := [6,b,c,a,18374966859430690800,d,e]
def S_163 : List (List ℕ) := [[6,b,c,a,18374966859431673855,g,d,e],[6,b,c,a,18374966859431673855,d,e,b3],[6,b,c,a,18374967224487182165,d,p,e],[6,b,c,a,18374967224487182165,d,e],[6,b,c,a,18374967890207113200,d,e],[6,b,c,a,18374967954631622655,g,d,e],[6,b,c,a,18374967954631622655,d,b2,e],[6,b,c,a,18379189048491114255,g,d,e],[6,b,c,a,18379752007034601233,d,e],[6,b,c,a,18388477864458649392,d,e],[6,b,c,a,18389322302273879859,a9,d,e],[6,b,c,a,18389322302273879859,g,d,e],[6,b,c,a,18397485201154441040,d,e],[6,b,c,a,18398892597513158485,a8,d,e],[6,b,c,a,18398892597513158485,g,d,e],[6,b,c,a,18410996206198128512,d,e],[6,b,c,a,18413248040372076424,g,d,e],[6,b,c,a,18419722480234004480,a6,d,e],[6,b,c,a,18420002855699152640,d,e],[6,b,c,a,18420003538605178880,a6,d,e],[6,b,c,a,18420003542883434240,d,e],[6,b,c,a,a6,a6,d,e],[6,b,c,a,a6,a8,d,e],[6,b,c,a,a6,a9,d,e],[6,b,c,a,a6,18441395967546425324,d,e],[6,b,c,a,a6,g,d,e],[6,b,c,a,a6,b1,d,e],[6,b,c,a,a6,d,d,e],[6,b,c,a,a6,d,18446639212082995360,e],[6,b,c,a,a6,d,p,e],[6,b,c,a,a6,d,T,e],[6,b,c,a,a6,d,R,e],[6,b,c,a,a6,d,b2,e],[6,b,c,a,a6,d,18446743665687658400,e],[6,b,c,a,a6,d,e]]
def K_164 : List ℕ := [6,b,c,a,a6,d,e,e]
def S_164 : List (List ℕ) := [[6,b,c,a,a6,d,e,18446744072109465760],[6,b,c,a,a6,d,e,S],[6,b,c,a,a6,d,e,q],[6,b,c,a,a6,d,e,Q],[6,b,c,a,a6,d,e,b3],[6,b,c,a,a6,d,e,18446744073703325600],[6,b,c,a,a6,d,e,l],[6,b,c,a,18422537230001766400,g,d,e],[6,b,c,a,18422724877122972330,g,d,e],[6,b,c,a,18422817605466914560,g,d,e],[6,b,c,a,18422818331321958400,g,d,e],[6,b,c,a,18422818334185269930,g,d,e],[6,b,c,a,18422818335600213760,g,d,e],[6,b,c,a,a8,a7,d,e],[6,b,c,a,a8,j,g,e],[6,b,c,a,a8,a5,d,e],[6,b,c,a,a8,k,g,d],[6,b,c,a,a8,a4,d,e],[6,b,c,a,a8,g,d,e],[6,b,c,a,18428729679490842624,a7,d,e],[6,b,c,a,18429010054955990784,d,e],[6,b,c,a,18429010875298873344,a7,d,e],[6,b,c,a,18429010879577128704,d,e],[6,b,c,a,a7,a7,d,e],[6,b,c,a,a7,a9,d,e],[6,b,c,a,a7,18440833009002938346,d,e],[6,b,c,a,a7,g,d,e],[6,b,c,a,a7,b1,d,e],[6,b,c,a,a7,d,d,e],[6,b,c,a,a7,d,p,e],[6,b,c,a,a7,d,18446674533894045888,e],[6,b,c,a,a7,d,T,e],[6,b,c,a,a7,d,R,e],[6,b,c,a,a7,d,b2,e],[6,b,c,a,a7,d,18446743803126611904,e],[6,b,c,a,a7,d,e],[6,b,c,a,a7,d,e,e],[6,b,c,a,a7,d,e,S],[6,b,c,a,a7,d,e,18446744072648442048],[6,b,c,a,a7,d,e,q],[6,b,c,a,a7,d,e,Q],[6,b,c,a,a7,d,e,b3],[6,b,c,a,a7,d,e,18446744073705422784]]
def K_165 : List ℕ := [6,b,c,a,a7,d,e,l]
def S_165 : List (List ℕ) := [[6,b,c,a,18432107379212156928,g,d,e],[6,b,c,a,18432332555757604044,g,d,e],[6,b,c,a,18432387754677305088,g,d,e],[6,b,c,a,18432388626559008768,g,d,e],[6,b,c,a,18432388629994982604,g,d,e],[6,b,c,a,18432388630837264128,g,d,e],[6,b,c,a,a9,j,g,e],[6,b,c,a,a9,a5,d,e],[6,b,c,a,a9,k,g,d],[6,b,c,a,a9,a4,d,e],[6,b,c,a,a9,g,d,e],[6,b,c,a,f4,d,e],[6,b,c,a,18441958926089912302,g,d,e],[6,b,c,a,18442240474082181120,j,g,e],[6,b,c,a,18442240474082181120,k,g,d],[6,b,c,a,18442240474082181120,g,d,e],[6,b,c,a,18442240478360371200,a4,d,e],[6,b,c,a,j,j,g,e],[6,b,c,a,j,f5,g,e],[6,b,c,a,j,a5,g,e],[6,b,c,a,j,a5,d,e],[6,b,c,a,j,a5,e],[6,b,c,a,j,k,g],[6,b,c,a,j,k,g,d],[6,b,c,a,j,k,g,e],[6,b,c,a,j,g,g,e],[6,b,c,a,j,g,18445242875265067690,e],[6,b,c,a,j,g,d0,e],[6,b,c,a,j,g,18445843354642861260,e],[6,b,c,a,j,g,d1,e],[6,b,c,a,j,g,b1,e],[6,b,c,a,j,g,d,e],[6,b,c,a,j,g,p,e],[6,b,c,a,j,g,T,e],[6,b,c,a,j,g,R,e],[6,b,c,a,j,g,b2,e],[6,b,c,a,j,g,e2,e],[6,b,c,a,j,g,e],[6,b,c,a,j,g,e,e],[6,b,c,a,j,g,e,S],[6,b,c,a,j,g,e,q],[6,b,c,a,j,g,e,Q]]
def K_166 : List ℕ := [6,b,c,a,j,g,e,b3]
def S_166 : List (List ℕ) := [[6,b,c,a,j,g,e,18446744073708503040],[6,b,c,a,j,g,e,e3],[6,b,c,a,j,g,e,l],[6,b,c,a,g2,g,d,e],[6,b,c,a,g2,d,p,e],[6,b,c,a,g2,d,e],[6,b,c,a,18442465603381939392,g,d,e],[6,b,c,a,f5,g,d,e],[6,b,c,a,e4,d,p,e],[6,b,c,a,e4,d,e],[6,b,c,a,18442520849547264000,a5,d,e],[6,b,c,a,18442520853825519360,b1,d,e],[6,b,c,a,18442520853825519360,d,e],[6,b,c,a,a5,a5,d,e],[6,b,c,a,a5,g,d,e],[6,b,c,a,a5,18445336333753450410,d,e],[6,b,c,a,a5,18445899429735890892,d,e],[6,b,c,a,a5,b1,d,e],[6,b,c,a,a5,d,d,e],[6,b,c,a,a5,d,p,e],[6,b,c,a,a5,d,T,e],[6,b,c,a,a5,d,R,e],[6,b,c,a,a5,d,b2,e],[6,b,c,a,a5,d,e],[6,b,c,a,a5,d,e,e],[6,b,c,a,a5,d,e,S],[6,b,c,a,a5,d,e,q],[6,b,c,a,a5,d,e,y],[6,b,c,a,a5,d,e,Q],[6,b,c,a,a5,d,e,b3],[6,b,c,a,a5,d,e,18446744073708568320],[6,b,c,a,a5,d,e,l],[6,b,c,a,a5,d,y],[6,b,c,a,18442521541036015520,d,p,e],[6,b,c,a,18442521541036015520,d,e],[6,b,c,a,18442521678474969024,d,T,e],[6,b,c,a,18442521678474969024,d,e],[6,b,c,a,k,k,g,d]]
def K_167 : List ℕ := [6,b,c,a,k,f6,g,d]
def S_167 : List (List ℕ) := [[6,b,c,a,k,a4,g,d],[6,b,c,a,k,a4,d],[6,b,c,a,k,a4,d,e],[6,b,c,a,k,g,g,d],[6,b,c,a,k,g,18445336675919506090,d],[6,b,c,a,k,g,d0,d],[6,b,c,a,k,g,18445899635035524300,d],[6,b,c,a,k,g,d1,d],[6,b,c,a,k,g,b1,d],[6,b,c,a,k,g,d],[6,b,c,a,k,g,d,d],[6,b,c,a,k,g,d,p],[6,b,c,a,k,g,d,T],[6,b,c,a,k,g,d,R],[6,b,c,a,k,g,d,b2],[6,b,c,a,k,g,d,18446744009284976640],[6,b,c,a,k,g,d,e2],[6,b,c,a,k,g,d,e],[6,b,c,a,k,g,d,S],[6,b,c,a,k,g,d,q],[6,b,c,a,k,g,d,Q],[6,b,c,a,k,g,d,b3],[6,b,c,a,k,g,d,e3],[6,b,c,a,k,g,d,l],[6,b,c,a,18442521883202071200,g,d,e],[6,b,c,a,g3,g,d,e],[6,b,c,a,g3,d,e],[6,b,c,a,g3,d,e,q],[6,b,c,a,f6,g,d,e],[6,b,c,a,e5,d,e],[6,b,c,a,e5,d,e,q],[6,b,c,a,a4,a4,d,e],[6,b,c,a,a4,g,d,e],[6,b,c,a,a4,18445336677345591210,d,e],[6,b,c,a,a4,18445899635891175372,d,e],[6,b,c,a,a4,b1,d,e],[6,b,c,a,a4,d,d,e],[6,b,c,a,a4,d,p,e],[6,b,c,a,a4,d,T,e],[6,b,c,a,a4,d,x,e],[6,b,c,a,a4,d,R,e],[6,b,c,a,a4,d,b2,e]]
def K_168 : List ℕ := [6,b,c,a,a4,d,18446744009285041920,e]
def S_168 : List (List ℕ) := [[6,b,c,a,a4,d,e],[6,b,c,a,a4,d,e,e],[6,b,c,a,a4,d,e,S],[6,b,c,a,a4,d,e,q],[6,b,c,a,a4,d,e,Q],[6,b,c,a,a4,d,e,b3],[6,b,c,a,a4,d,e,l],[6,b,c,a,a4,x,e],[6,b,c,a,18442521884628156320,d,e],[6,b,c,a,18442521884628156320,d,e,S],[6,b,c,a,18442521884630253504,d,e],[6,b,c,a,18442521884630253504,d,e,q],[6,b,c,a,18442521884633333760,g,d,e],[6,b,c,a,18442521884633399040,d,e],[6,b,c,a,18442521884633399040,d,e,l],[6,b,c,a,g,g,d,e],[6,b,c,a,g,18442521884634382335,d,e],[6,b,c,a,g,18442521949057908735,d,e],[6,b,c,a,g,18443366322448629747,d,e],[6,b,c,a,g,18443929280992116725,d,e],[6,b,c,a,g,18444773718807347192,d,e],[6,b,c,a,g,c4,d0,e],[6,b,c,a,g,c4,d,e],[6,b,c,a,g,c4,e],[6,b,c,a,g,18445242875265067690,d,e],[6,b,c,a,g,18445336634401161200,d,e],[6,b,c,a,g,d2,d0,d],[6,b,c,a,g,d2,d],[6,b,c,a,g,d2,d,e],[6,b,c,a,g,18445336675919506090,d,e],[6,b,c,a,g,18445336677350178800,d,e],[6,b,c,a,g,d0,d,e],[6,b,c,a,g,d3,d1,e],[6,b,c,a,g,d3,d,e],[6,b,c,a,g,d3,e],[6,b,c,a,g,18445843354642861260,d,e]]
def K_169 : List ℕ := [6,b,c,a,g,18445899584354713584,d,e]
def S_169 : List (List ℕ) := [[6,b,c,a,g,c5,d1,d],[6,b,c,a,g,c5,d],[6,b,c,a,g,c5,d,e],[6,b,c,a,g,18445899635035524300,d,e],[6,b,c,a,g,18445899635893534704,d,e],[6,b,c,a,g,d1,d,e],[6,b,c,a,g,18446462594437808126,d,e],[6,b,c,a,g,b1,d,e],[6,b,c,a,g,18446462601596108800,d,e],[6,b,c,a,g,i1,d,e],[6,b,c,a,g,18446462602775101440,d,e],[6,b,c,a,g,18446462603011031040,d,e],[6,b,c,a,g,c6,d,e],[6,b,c,a,g,c6,e],[6,b,c,a,g,c6,e,e3],[6,b,c,a,g,d,d,e],[6,b,c,a,g,d,18446462603027808255,e],[6,b,c,a,g,d,c9,e],[6,b,c,a,g,d,18446463698244403455,e],[6,b,c,a,g,d,18446479160126672655,e],[6,b,c,a,g,d,18446518897164104499,e],[6,b,c,a,g,d,18446556426588345685,e],[6,b,c,a,g,d,Z,e],[6,b,c,a,g,d,18446639212082995360,e],[6,b,c,a,g,d,18446649520004508160,e],[6,b,c,a,g,d,18446650207199275680,e],[6,b,c,a,g,d,i3,e],[6,b,c,a,g,d,18446650248717314730,e],[6,b,c,a,g,d,V,e],[6,b,c,a,g,d,p,e],[6,b,c,a,g,d,18446674533894045888,e],[6,b,c,a,g,d,18446686903399861248,e],[6,b,c,a,g,d,18446687728033582272,e],[6,b,c,a,g,d,18446687775278235648,e],[6,b,c,a,g,d,18446687778714209484,e],[6,b,c,a,g,d,18446687779573137408,e],[6,b,c,a,g,d,T,e],[6,b,c,a,g,d,18446725308997431022,e],[6,b,c,a,g,d,18446726485818470400,e],[6,b,c,a,g,d,18446727512315658240,e],[6,b,c,a,g,d,18446727516357980400,e],[6,b,c,a,g,d,x,e],[6,b,c,a,g,d,R,e],[6,b,c,a,g,d,18446738554676574970,e],[6,b,c,a,g,d,18446740762289765628,e]]
def K_170 : List ℕ := [6,b,c,a,g,d,18446742974197923840,e]
def S_170 : List (List ℕ) := [[6,b,c,a,g,d,18446742978476179200,e],[6,b,c,a,g,d,18446742978492825600,e],[6,b,c,a,g,d,b2,e],[6,b,c,a,g,d,18446743708637331370,e],[6,b,c,a,g,d,18446743854666219468,e],[6,b,c,a,g,d,c7],[6,b,c,a,g,d,c7,e2],[6,b,c,a,g,d,c7,e],[6,b,c,a,g,d,18446744009284059120,e],[6,b,c,a,g,d,18446744009284976640,e],[6,b,c,a,g,d,e2,e],[6,b,c,a,g,d,18446744052234715130,e],[6,b,c,a,g,d,18446744060824649724,e],[6,b,c,a,g,d,e],[6,b,c,a,g,d,e,e],[6,b,c,a,g,d,e,18446744069414649855],[6,b,c,a,g,d,e,c8],[6,b,c,a,g,d,e,18446744069431296255],[6,b,c,a,g,d,e,18446744069667229455],[6,b,c,a,g,d,e,18446744070273577779],[6,b,c,a,g,d,e,18446744070846240085],[6,b,c,a,g,d,e,Y],[6,b,c,a,g,d,e,18446744072109465760],[6,b,c,a,g,d,e,18446744072266754560],[6,b,c,a,g,d,e,18446744072277240480],[6,b,c,a,g,d,e,18446744072277852160],[6,b,c,a,g,d,e,S],[6,b,c,a,g,d,e,18446744072648442048],[6,b,c,a,g,d,e,18446744072837188608],[6,b,c,a,g,d,e,18446744072849771712],[6,b,c,a,g,d,e,U],[6,b,c,a,g,d,e,q],[6,b,c,a,g,d,e,18446744073423220462],[6,b,c,a,g,d,e,18446744073441177600],[6,b,c,a,g,d,e,y],[6,b,c,a,g,d,e,Q],[6,b,c,a,g,d,e,18446744073625336570],[6,b,c,a,g,d,e,18446744073659022588],[6,b,c,a,g,d,e,18446744073692774400],[6,b,c,a,g,d,e,b3],[6,b,c,a,g,d,e,18446744073703980970],[6,b,c,a,g,d,e,18446744073706209228],[6,b,c,a,g,d,e,18446744073708503040],[6,b,c,a,g,d,e,e3],[6,b,c,a,g,d,e,18446744073709223930]]
def K_171 : List ℕ := [6,b,c,a,g,d,e,18446744073709355004]
def S_171 : List (List ℕ) := [[6,b,c,a,g,d,e,l],[6,b,c,a,g,d,e,18446744073709529770],[6,b,c,a,g,d,e,18446744073709538508],[6,b,c,a,g,d,e,18446744073709547760],[6,b,c,a,g,d,e,18446744073709551360],[6,b,c,a,g,d,e,18446744073709551600],[6,b,c,a,g,d,e,18446744073709551615],[6,b,c,a,g,d,c8],[6,b,c,a,g,d,Y],[6,b,c,a,g,d,S,q],[6,b,c,a,g,d,U],[6,b,c,a,g,d,q,l],[6,b,c,a,g,d,y],[6,b,c,a,g,d,Q,l],[6,b,c,a,g,c9,e],[6,b,c,a,g,Z,e],[6,b,c,a,g,V,e],[6,b,c,a,g,p,T,e],[6,b,c,a,g,p,e,l],[6,b,c,a,g,x,e],[6,b,c,a,g,R,e,l],[6,b,c,17361641481391046655,f,d,e,Q],[6,b,c,17361658038237331455,f,d,R,e],[6,b,c,b9,f,g,d,e],[6,b,c,b9,g,d,e],[6,b,c,17433981653976478193,f,d,e],[6,b,c,17578661999652631539,a1,f,d,e],[6,b,c,17723342345328784885,a0,f,d,e],[6,b,c,g1,f,d,e],[6,b,c,h2,f,g,d,e],[6,b,c,h2,g,d,e]]
def K_172 : List ℕ := [6,b,c,c2,H,f,d,e]
def S_172 : List (List ℕ) := [[6,b,c,c2,f,d,e],[6,b,c,e0,a1,f,d,e],[6,b,c,e0,f,d,e,Q],[6,b,c,e6,f,g,d,e],[6,b,c,e6,g,d,e],[6,b,c,a0,d9,f,d,e],[6,b,c,a0,a1,g,d,e],[6,b,c,a0,f,f6,d,e],[6,b,c,a0,g,d,e,Q],[6,b,c,c3,G,f,d,e],[6,b,c,c3,f,d,e],[6,b,c,d9,f,d,R,e],[6,b,c,e7,f,g,d,e],[6,b,c,e7,g,d,e],[6,b,c,a1,f,f5,d,e],[6,b,c,a1,g,d,R,e],[6,b,c,18374686479671623680,f,18442505391707320560,d,e],[6,b,c,G,f,18442505391707320560,d,e],[6,b,c,H,f,18442505391707320560,d,e],[6,b,c,f,18442505391707320560,b1,d,e],[6,b,c,f,18442505391707320560,d,e],[6,b,c,f,f5,d,e,Q],[6,b,c,f,f6,d,R,e],[6,b,c,f,g,d,18446727516357980400,e],[6,b,c,g,b1,d,18446727516357980400,e],[6,b,c,g,d,18446727516357980400,e],[6,b,c,g,d,R,e,Q],[6,b,14757395259826634751,a,f,d,e,q],[6,b,14757451553104003071,a,f,d,T,e],[6,b,d5,a,f,g,d,e],[6,b,d5,a,f,d,e],[6,b,d5,a,g,d,e],[6,b,14771750701826559231,a,f,a9,d,e],[6,b,14974415777481871311,a,a1,f,d,e],[6,b,15987178197214944733,w,a,f,d,e],[6,b,16204198715190198464,n,a,f,d,e]]
def K_173 : List ℕ := [6,b,D,w,f,d,e,q]
def S_173 : List (List ℕ) := [[6,b,f8,C,a,f,d,e],[6,b,f8,a,f,d,e],[6,b,i7,B,a,f,d,e],[6,b,i7,a,f,d,e],[6,b,17072280789786094828,a,f,d,T,e],[6,b,17072280789786094828,a,f,d,e,q],[6,b,d8,n,a,f,d,e],[6,b,d8,n,a,d,e],[6,b,a2,w,a,d,e,q],[6,b,g8,a,H,f,d,e],[6,b,g8,a,f,d,e],[6,b,17207390840222969548,a,f,d,e,q],[6,b,17216698428919906304,n,a,f,d,e],[6,b,E,w,a,f,e,q],[6,b,17216923605465353420,a,f,b1,d,e],[6,b,17216923605465353420,a,f,d,e],[6,b,17216923606038006988,a,a1,f,d,e],[6,b,17216923606038006988,a,f,d,e,q],[6,b,F,n,w,a,f,d],[6,b,F,n,a,f,d],[6,b,F,n,a,f,d,e],[6,b,F,w,a,f,d,q],[6,b,n,n,a,f,d,e],[6,b,n,w,a,f,d,e],[6,b,n,b4,a,f,d,e],[6,b,n,C,a,f,d,e],[6,b,n,B,a,f,d],[6,b,n,B,a,f,d,e],[6,b,n,a,a,f,d,e],[6,b,n,a,e6,f,d,e],[6,b,n,a,a0,f,d,e],[6,b,n,a,a1,f,d,e],[6,b,n,a,18374403900837788924,f,d,e],[6,b,n,a,G,f,d,e],[6,b,n,a,H,f,d,e],[6,b,n,a,f,f,d,e],[6,b,n,a,f,18422818335600213760,d,e],[6,b,n,a,f,a8,d,e]]
def K_174 : List ℕ := [6,b,n,a,f,a9,d,e]
def S_174 : List (List ℕ) := [[6,b,n,a,f,18441958926087684044,d,e],[6,b,n,a,f,g,d,e],[6,b,n,a,f,b1,d,e],[6,b,n,a,f,d,d,e],[6,b,n,a,f,d,V,e],[6,b,n,a,f,d,p,e],[6,b,n,a,f,d,T,e],[6,b,n,a,f,d,18446725308997422284,e],[6,b,n,a,f,d,R,e],[6,b,n,a,f,d,b2,e],[6,b,n,a,f,d,e],[6,b,n,a,f,d,e,e],[6,b,n,a,f,d,e,S],[6,b,n,a,f,d,e,q],[6,b,n,a,f,d,e,Q],[6,b,n,a,f,d,e,b3],[6,b,n,a,f,d,e,l],[6,b,n,a,f,d,S],[6,b,n,a,f,d,l],[6,b,n,a,f,V,e],[6,b,n,a,g,d,e],[6,b,w,B,a,f,d,q],[6,b,w,a,18229670572478745804,f,d,e],[6,b,w,a,18229723554386857164,f,d,e],[6,b,w,a,N,d,e,q],[6,b,w,a,f,18432388629994982604,d,e],[6,b,w,a,f,d,18446687778714209484,e],[6,b,w,a,f,d,e,q],[6,b,w,a,f,d,Y],[6,b,w,a,f,d,S,q],[6,b,w,a,f,d,q,l],[6,b,w,a,g,d,e,q],[6,12297829383904690175,c,a,f,d,e,S],[6,12297923206033637375,c,a,f,d,p,e],[6,e1,c,a,f,g,d,e],[6,e1,c,a,f,d,e],[6,e1,c,a,g,d,e]]
def K_175 : List ℕ := [6,12321755120571230975,c,a,f,a8,d,e]
def S_175 : List (List ℕ) := [[6,12659530246663417775,c,a,a0,f,d,e],[6,13527612320720337851,c,w,a,f,d,e],[6,13889101254044418048,c,i8,a,f,d,e],[6,13889101254044418048,c,o,a,f,d,e],[6,i2,c,f7,a,f,d,e],[6,L,c,i8,a,f,d,e],[6,L,c,f7,a,f,d,e],[6,L,c,o,a,f,d,e],[6,i0,c,h0,a,f,d,e],[6,i0,c,o,a,f,d,e],[6,J,c,h0,a,f,d,e],[6,J,c,o,a,f,d,e],[6,14757170078986272768,c,17216886075468458666,a,f,d,e],[6,14757170078986272768,c,o,a,f,d,e],[6,A,c,i8,a,f,d,e],[6,A,c,d7,o,a,d,e],[6,A,c,h0,a,f,d,e],[6,A,c,E,o,a,f,e],[6,A,c,17216886075468458666,a,f,d,e],[6,A,c,o,C,a,f,e],[6,A,c,o,a,f,d,e],[6,A,c,o,a,f,d,U],[6,A,c,o,a,f,T,e],[6,A,c,o,a,f,e,l],[6,A,c,o,a,g,d,e],[6,f3,c,o,a,f,d,e],[6,f3,w,a,f,d,p,e],[6,P,c,f7,a,f,d,e],[6,P,c,17216886075468458666,a,f,d,e],[6,P,c,o,a,f,d,e],[6,c,c,o,a,f,d,e],[6,c,15987028079517979989,a,f,d,e],[6,c,16204128072107073696,o,a,f,d,e],[6,c,D,w,f,d,p,e],[6,c,i8,C,a,f,d,e],[6,c,i8,a,f,d,e],[6,c,f7,B,a,f,d,e],[6,c,f7,a,f,d,e],[6,c,16927600444109941482,a,f,d,p,e],[6,c,16927600444109941482,a,f,d,e,S],[6,c,d7,o,a,f,d,e],[6,c,d7,o,a,d,e]]
def K_176 : List ℕ := [6,c,a2,w,a,d,p,e]
def S_176 : List (List ℕ) := [[6,c,h0,a,G,f,d,e],[6,c,h0,a,f,d,e],[6,c,17197820544983690922,a,f,d,p,e],[6,c,E,o,w,a,f,e],[6,c,E,o,a,f,d,e],[6,c,E,o,a,f,e],[6,c,E,w,a,f,p,e],[6,c,17216886072605147136,o,a,f,d,e],[6,c,17216886075468458666,a,f,b1,d,e],[6,c,17216886075468458666,a,f,d,e],[6,c,o,o,a,f,d,e],[6,c,o,w,a,f,d,e],[6,c,o,b4,a,f,d,e],[6,c,o,C,a,f,d,e],[6,c,o,C,a,f,e],[6,c,o,B,a,f,d,e],[6,c,o,a,a,f,d,e],[6,c,o,a,a0,f,d,e],[6,c,o,a,e7,f,d,e],[6,c,o,a,a1,f,d,e],[6,c,o,a,18374399485645093626,f,d,e],[6,c,o,a,G,f,d,e],[6,c,o,a,H,f,d,e],[6,c,o,a,f,f,d,e],[6,c,o,a,f,a8,d,e],[6,c,o,a,f,18432387754677305088,d,e],[6,c,o,a,f,a9,d,e],[6,c,o,a,f,18441958634032136106,d,e],[6,c,o,a,f,g,d,e],[6,c,o,a,f,b1,d,e],[6,c,o,a,f,d,d,e],[6,c,o,a,f,d,p,e],[6,c,o,a,f,d,T,e],[6,c,o,a,f,d,R,e],[6,c,o,a,f,d,b2,e],[6,c,o,a,f,d,e],[6,c,o,a,f,d,e,e],[6,c,o,a,f,d,e,S],[6,c,o,a,f,d,e,U],[6,c,o,a,f,d,e,q],[6,c,o,a,f,d,e,18446744073423202986]]
def K_177 : List ℕ := [6,c,o,a,f,d,e,Q]
def S_177 : List (List ℕ) := [[6,c,o,a,f,d,e,b3],[6,c,o,a,f,d,e,l],[6,c,o,a,f,d,U],[6,c,o,a,f,T,e],[6,c,o,a,f,e,l],[6,c,o,a,g,d,e],[6,c,F,w,a,f,d,p],[6,c,17216961134316923562,a,a0,f,d,e],[6,c,17216961134316923562,a,f,d,p,e],[6,c,w,C,a,f,p,e],[6,c,w,a,18084954904991541930,f,d,e],[6,c,w,a,18085043208171727530,f,d,e],[6,c,w,a,M,d,p,e],[6,c,w,a,f,18422724877122972330,d,e],[6,c,w,a,f,d,18446650248717314730,e],[6,c,w,a,f,d,p,e],[6,c,w,a,f,Z,e],[6,c,w,a,f,p,T,e],[6,c,w,a,f,p,e,l],[6,c,w,a,g,d,p,e],[6,w,a,f,d,p,e,q],[7,0,t,b,c,a,f,d],[7,0,t,b,c,a,f,d,e],[7,0,u,b,c,a,f,d,e],[7,0,u,b,c,a,f,e],[7,0,v,b,c,a,f,d,e],[7,0,v,b,c,a,d,e],[7,0,m,b,c,a,f,d,e],[7,0,m,b,c,f,d,e],[7,0,r,b,c,a,f,d,e]]
def K_178 : List ℕ := [7,0,r,b,a,f,d,e]
def S_178 : List (List ℕ) := [[7,0,s,b,c,a,f,d,e],[7,0,s,c,a,f,d,e],[7,0,b,c,a,f,d,e],[7,65535,b,c,a,f,d,e],[7,65535,b,c,a,f,d,e,l],[7,16711935,b,c,a,f,d,e],[7,16711935,b,c,a,f,d,e,b3],[7,252645135,b,c,a,f,d,e],[7,252645135,b,c,a,f,d,e,Q],[7,858993459,b,c,a,f,d,e],[7,858993459,b,c,a,f,d,e,q],[7,1431655765,b,c,a,f,d,e],[7,1431655765,b,c,a,f,d,e,S],[7,2863311530,t,b,c,a,f,d],[7,2863311530,t,b,c,a,f,d,e],[7,2863311530,b,c,a,f,d,e],[7,3435973836,t,b,c,a,f,d],[7,3435973836,t,b,c,a,f,d,e],[7,3435973836,b,c,a,f,d,e],[7,4042322160,t,b,c,a,f,d]]
def K_179 : List ℕ := [7,4042322160,t,b,c,a,f,d,e]
def S_179 : List (List ℕ) := [[7,4042322160,b,c,a,f,d,e],[7,4278255360,t,b,c,a,f,d],[7,4278255360,t,b,c,a,f,d,e],[7,4278255360,b,c,a,f,d,e],[7,4294901760,t,b,c,a,f,d],[7,4294901760,t,b,c,a,f,d,e],[7,4294901760,b,c,a,f,d,e],[7,t,t,b,c,a,f,d],[7,t,t,b,c,a,f,d,e],[7,t,u,b,c,a,f],[7,t,u,b,c,a,f,d],[7,t,u,b,c,a,f,d,e],[7,t,u,b,c,a,f,e],[7,t,v,b,c,a,f,d],[7,t,v,b,c,a,f,d,e],[7,t,v,b,c,a,d],[7,t,v,b,c,a,d,e],[7,t,m,b,c,a,f,d]]
def K_180 : List ℕ := [7,t,m,b,c,a,f,d,e]
def S_180 : List (List ℕ) := [[7,t,m,b,c,f,d],[7,t,m,b,c,f,d,e],[7,t,r,b,c,a,f,d],[7,t,r,b,c,a,f,d,e],[7,t,r,b,a,f,d],[7,t,r,b,a,f,d,e],[7,t,s,b,c,a,f,d],[7,t,s,b,c,a,f,d,e],[7,t,s,c,a,f,d],[7,t,s,c,a,f,d,e],[7,t,a3,b,c,a,f,d],[7,t,a3,b,c,a,f,d,e],[7,t,K,b,c,a,f,d],[7,t,K,b,c,a,f,d,e],[7,t,I,b,c,a,f,d],[7,t,I,b,c,a,f,d,e],[7,t,O,b,c,a,f,d],[7,t,O,b,c,a,f,d,e]]
def K_181 : List ℕ := [7,t,z,b,c,a,f,d]
def S_181 : List (List ℕ) := [[7,t,z,b,c,a,f,d,e],[7,t,b,b,c,a,f,d],[7,t,b,b,c,a,f,d,e],[7,t,b,12297829383904690175,c,a,f,d],[7,t,b,12297829383904690175,c,a,f,d,e],[7,t,b,L,c,a,f,d],[7,t,b,L,c,a,f,d,e],[7,t,b,J,c,a,f,d],[7,t,b,J,c,a,f,d,e],[7,t,b,A,c,a,f,d],[7,t,b,A,c,a,f,d,e],[7,t,b,P,c,a,f,d],[7,t,b,P,c,a,f,d,e],[7,t,b,c,c,a,f,d],[7,t,b,c,c,a,f,d,e],[7,t,b,c,14757395259826634751,a,f,d],[7,t,b,c,14757395259826634751,a,f,d,e],[7,t,b,c,w,a,f,d],[7,t,b,c,w,a,f,d,e],[7,t,b,c,b4,a,f,d],[7,t,b,c,b4,a,f,d,e]]
def K_182 : List ℕ := [7,t,b,c,C,a,f,d]
def S_182 : List (List ℕ) := [[7,t,b,c,C,a,f,d,e],[7,t,b,c,B,a,f,d],[7,t,b,c,B,a,f,d,e],[7,t,b,c,a,a,f,d],[7,t,b,c,a,a,f,d,e],[7,t,b,c,a,17361641481391046655,f,d],[7,t,b,c,a,17361641481391046655,f,d,e],[7,t,b,c,a,a0,f,d],[7,t,b,c,a,a0,f,d,e],[7,t,b,c,a,a1,f,d],[7,t,b,c,a,a1,f,d,e],[7,t,b,c,a,G,f,d],[7,t,b,c,a,G,f,d,e],[7,t,b,c,a,H,f,d],[7,t,b,c,a,H,f,d,e],[7,t,b,c,a,f,f,d],[7,t,b,c,a,f,f,d,e],[7,t,b,c,a,f,18374966859431673855,d],[7,t,b,c,a,f,18374966859431673855,d,e],[7,t,b,c,a,f,a8,d],[7,t,b,c,a,f,a8,d,e]]
def K_183 : List ℕ := [7,t,b,c,a,f,a9,d]
def S_183 : List (List ℕ) := [[7,t,b,c,a,f,a9,d,e],[7,t,b,c,a,f,g,d],[7,t,b,c,a,f,g,d,e],[7,t,b,c,a,f,b1,d],[7,t,b,c,a,f,b1,d,e],[7,t,b,c,a,f,d],[7,t,b,c,a,f,d,d],[7,t,b,c,a,f,d,d,e],[7,t,b,c,a,f,d,18446462603027808255],[7,t,b,c,a,f,d,18446462603027808255,e],[7,t,b,c,a,f,d,p],[7,t,b,c,a,f,d,p,e],[7,t,b,c,a,f,d,T],[7,t,b,c,a,f,d,T,e],[7,t,b,c,a,f,d,R],[7,t,b,c,a,f,d,R,e],[7,t,b,c,a,f,d,b2],[7,t,b,c,a,f,d,b2,e],[7,t,b,c,a,f,d,e],[7,t,b,c,a,f,d,e,e],[7,t,b,c,a,f,d,e,S]]
def K_184 : List ℕ := [7,t,b,c,a,f,d,e,q]
def S_184 : List (List ℕ) := [[7,t,b,c,a,f,d,e,Q],[7,t,b,c,a,f,d,e,b3],[7,t,b,c,a,f,d,e,l],[7,t,b,c,a,f,d,e,18446744073709551615],[7,t,b,c,a,f,d,S],[7,t,b,c,a,f,d,q],[7,t,b,c,a,f,d,Q],[7,t,b,c,a,f,d,b3],[7,t,b,c,a,f,d,l],[7,t,b,c,a,f,d,18446744073709551615],[7,t,b,c,a,g,d],[7,t,b,c,a,g,d,e],[7,1095216660735,b,c,a,f,d,b2,e],[7,1095216660735,b,c,a,f,d,e],[7,16557098929935,b,c,a,f,d,R,e],[7,16557098929935,b,c,a,f,d,e],[7,56294136361779,b,c,a,f,d,T,e],[7,56294136361779,b,c,a,f,d,e],[7,93823560602965,b,c,a,f,d,p,e],[7,93823560602965,b,c,a,f,d,e]]
def K_185 : List ℕ := [7,187647121205930,u,b,c,a,f,d,e]
def S_185 : List (List ℕ) := [[7,187647121205930,u,b,c,a,f,e],[7,187647121205930,b,c,a,f,d,e],[7,225176545447116,u,b,c,a,f,d,e],[7,225176545447116,u,b,c,a,f,e],[7,225176545447116,b,c,a,f,d,e],[7,264913582878960,u,b,c,a,f,d,e],[7,264913582878960,u,b,c,a,f,e],[7,264913582878960,b,c,a,f,d,e],[7,280375465148160,u,b,c,a,f,d,e],[7,280375465148160,u,b,c,a,f,e],[7,280375465148160,b,c,a,f,d,e],[7,281470681743360,u,b,c,a,f,d,e],[7,281470681743360,u,b,c,a,f,e],[7,281470681743360,b,c,a,f,d,e],[7,u,u,b,c,a,f,d,e],[7,u,u,b,c,a,f,e],[7,u,v,b,c,a,f,d,e],[7,u,v,b,c,a,f,e]]
def K_186 : List ℕ := [7,u,v,b,c,a,d,e]
def S_186 : List (List ℕ) := [[7,u,v,b,c,a,e],[7,u,m,b,c,a,f,d,e],[7,u,m,b,c,a,f,e],[7,u,m,b,c,f,d,e],[7,u,m,b,c,f,e],[7,u,r,b,c,a,f,d,e],[7,u,r,b,c,a,f,e],[7,u,r,b,a,f,d,e],[7,u,r,b,a,f,e],[7,u,s,b,c,a,f,d,e],[7,u,s,b,c,a,f,e],[7,u,s,c,a,f,d,e],[7,u,s,c,a,f,e],[7,u,a3,b,c,a,f,d,e],[7,u,a3,b,c,a,f,e],[7,u,K,b,c,a,f,d,e],[7,u,K,b,c,a,f,e],[7,u,I,b,c,a,f,d,e]]
def K_187 : List ℕ := [7,u,I,b,c,a,f,e]
def S_187 : List (List ℕ) := [[7,u,O,b,c,a,f,d,e],[7,u,O,b,c,a,f,e],[7,u,z,b,c,a,f,d,e],[7,u,z,b,c,a,f,e],[7,u,b,b,c,a,f,d,e],[7,u,b,b,c,a,f,e],[7,u,b,12297923206033637375,c,a,f,d,e],[7,u,b,12297923206033637375,c,a,f,e],[7,u,b,L,c,a,f,d,e],[7,u,b,L,c,a,f,e],[7,u,b,J,c,a,f,d,e],[7,u,b,J,c,a,f,e],[7,u,b,A,c,a,f,d,e],[7,u,b,A,c,a,f,e],[7,u,b,P,c,a,f,d,e],[7,u,b,P,c,a,f,e],[7,u,b,c,c,a,f,d,e],[7,u,b,c,c,a,f,e],[7,u,b,c,14757451553104003071,a,f,d,e],[7,u,b,c,14757451553104003071,a,f,e],[7,u,b,c,w,a,f,d,e]]
def K_188 : List ℕ := [7,u,b,c,w,a,f,e]
def S_188 : List (List ℕ) := [[7,u,b,c,b4,a,f,d,e],[7,u,b,c,b4,a,f,e],[7,u,b,c,C,a,f,d,e],[7,u,b,c,C,a,f,e],[7,u,b,c,B,a,f,d,e],[7,u,b,c,B,a,f,e],[7,u,b,c,a,a,f,d,e],[7,u,b,c,a,a,f,e],[7,u,b,c,a,17361658038237331455,f,d,e],[7,u,b,c,a,17361658038237331455,f,e],[7,u,b,c,a,a0,f,d,e],[7,u,b,c,a,a0,f,e],[7,u,b,c,a,a1,f,d,e],[7,u,b,c,a,a1,f,e],[7,u,b,c,a,G,f,d,e],[7,u,b,c,a,G,f,e],[7,u,b,c,a,H,f,d,e],[7,u,b,c,a,H,f,e],[7,u,b,c,a,f,f,d,e],[7,u,b,c,a,f,f,e],[7,u,b,c,a,f,18374967954631622655,d,e]]
def K_189 : List ℕ := [7,u,b,c,a,f,18374967954631622655,e]
def S_189 : List (List ℕ) := [[7,u,b,c,a,f,a8,d,e],[7,u,b,c,a,f,a8,e],[7,u,b,c,a,f,a9,d,e],[7,u,b,c,a,f,a9,e],[7,u,b,c,a,f,g,d,e],[7,u,b,c,a,f,g,e],[7,u,b,c,a,f,b1,d,e],[7,u,b,c,a,f,b1,e],[7,u,b,c,a,f,d,d,e],[7,u,b,c,a,f,d,p,e],[7,u,b,c,a,f,d,T,e],[7,u,b,c,a,f,d,R,e],[7,u,b,c,a,f,d,b2,e],[7,u,b,c,a,f,d,e],[7,u,b,c,a,f,d,e,e],[7,u,b,c,a,f,d,e,18446744069414649855],[7,u,b,c,a,f,d,e,S],[7,u,b,c,a,f,d,e,q],[7,u,b,c,a,f,d,e,Q],[7,u,b,c,a,f,d,e,b3],[7,u,b,c,a,f,d,e,l],[7,u,b,c,a,f,d,e,18446744073709551615],[7,u,b,c,a,f,p,e],[7,u,b,c,a,f,T,e],[7,u,b,c,a,f,R,e]]
def K_190 : List ℕ := [7,u,b,c,a,f,b2,e]
def S_190 : List (List ℕ) := [[7,u,b,c,a,f,e],[7,u,b,c,a,f,e,e],[7,u,b,c,a,f,e,18446744069414649855],[7,u,b,c,a,f,e,S],[7,u,b,c,a,f,e,q],[7,u,b,c,a,f,e,Q],[7,u,b,c,a,f,e,b3],[7,u,b,c,a,f,e,l],[7,u,b,c,a,f,e,18446744073709551615],[7,u,b,c,a,g,d,e],[7,u,b,c,a,g,e],[7,281474976710655,b,c,a,f,b1,d,e],[7,281474976710655,b,c,a,f,d,e],[7,b6,b,c,a,f,g,d,e],[7,b6,b,c,a,f,d,e],[7,b6,b,c,a,g,d,e]]
def K_191 : List ℕ := [7,b6,b,c,a,d,e]
def S_191 : List (List ℕ) := [[7,14355442858917939,b,c,a,f,a9,d,e],[7,14355442858917939,b,c,a,f,d,e],[7,23925738098196565,b,c,a,f,a8,d,e],[7,23925738098196565,b,c,a,f,d,e],[7,47851476196393130,v,b,c,a,f,d,e],[7,47851476196393130,v,b,c,a,d,e],[7,47851476196393130,b,c,a,f,d,e],[7,57421771435671756,v,b,c,a,f,d,e],[7,57421771435671756,v,b,c,a,d,e],[7,57421771435671756,b,c,a,f,d,e],[7,67555025218437360,v,b,c,a,f,d,e],[7,67555025218437360,v,b,c,a,d,e],[7,67555025218437360,b,c,a,f,d,e],[7,71776119077928960,v,b,c,a,f,d,e],[7,71776119077928960,v,b,c,a,d,e],[7,71776119077928960,b,c,a,f,d,e],[7,71777214277877760,v,b,c,a,f,d,e],[7,71777214277877760,v,b,c,a,d,e],[7,71777214277877760,b,c,a,f,d,e]]
def K_192 : List ℕ := [7,v,v,b,c,a,f,d,e]
def S_192 : List (List ℕ) := [[7,v,v,b,c,a,d,e],[7,v,m,b,c,a,f,d,e],[7,v,m,b,c,a,d,e],[7,v,m,b,c,f,d,e],[7,v,m,b,c,d,e],[7,v,r,b,c,a,f,d,e],[7,v,r,b,c,a,d,e],[7,v,r,b,a,f,d,e],[7,v,r,b,a,d,e],[7,v,s,b,c,a,f,d,e],[7,v,s,b,c,a,d,e],[7,v,s,c,a,f,d,e],[7,v,s,c,a,d,e],[7,v,a3,b,c,a,f,d,e],[7,v,a3,b,c,a,d,e],[7,v,K,b,c,a,f,d,e],[7,v,K,b,c,a,d,e],[7,v,I,b,c,a,f,d,e]]
def K_193 : List ℕ := [7,v,I,b,c,a,d,e]
def S_193 : List (List ℕ) := [[7,v,O,b,c,a,f,d,e],[7,v,O,b,c,a,d,e],[7,v,z,b,c,a,f,d,e],[7,v,z,b,c,a,d,e],[7,v,b,b,c,a,f,d,e],[7,v,b,b,c,a,d,e],[7,v,b,12321755120571230975,c,a,f,d,e],[7,v,b,12321755120571230975,c,a,d,e],[7,v,b,L,c,a,f,d,e],[7,v,b,L,c,a,d,e],[7,v,b,J,c,a,f,d,e],[7,v,b,J,c,a,d,e],[7,v,b,A,c,a,f,d,e],[7,v,b,A,c,a,d,e],[7,v,b,P,c,a,f,d,e],[7,v,b,P,c,a,d,e],[7,v,b,c,c,a,f,d,e],[7,v,b,c,c,a,d,e],[7,v,b,c,14771750701826559231,a,f,d,e],[7,v,b,c,14771750701826559231,a,d,e],[7,v,b,c,w,a,f,d,e]]
def K_194 : List ℕ := [7,v,b,c,w,a,d,e]
def S_194 : List (List ℕ) := [[7,v,b,c,b4,a,f,d,e],[7,v,b,c,b4,a,d,e],[7,v,b,c,C,a,f,d,e],[7,v,b,c,C,a,d,e],[7,v,b,c,B,a,f,d,e],[7,v,b,c,B,a,d,e],[7,v,b,c,a,a,f,d,e],[7,v,b,c,a,a,d,e],[7,v,b,c,a,b9,f,d,e],[7,v,b,c,a,b9,d,e],[7,v,b,c,a,a0,f,d,e],[7,v,b,c,a,a0,d,e],[7,v,b,c,a,a1,f,d,e],[7,v,b,c,a,a1,d,e],[7,v,b,c,a,G,f,d,e],[7,v,b,c,a,G,d,e],[7,v,b,c,a,H,f,d,e],[7,v,b,c,a,H,d,e],[7,v,b,c,a,f,f,d,e],[7,v,b,c,a,f,a8,d,e],[7,v,b,c,a,f,a9,d,e],[7,v,b,c,a,f,g,d,e],[7,v,b,c,a,f,b1,d,e]]
def K_195 : List ℕ := [7,v,b,c,a,f,d,d,e]
def S_195 : List (List ℕ) := [[7,v,b,c,a,f,d,18446463698244403455,e],[7,v,b,c,a,f,d,p,e],[7,v,b,c,a,f,d,T,e],[7,v,b,c,a,f,d,R,e],[7,v,b,c,a,f,d,b2,e],[7,v,b,c,a,f,d,e],[7,v,b,c,a,f,d,e,e],[7,v,b,c,a,f,d,e,18446744069431296255],[7,v,b,c,a,f,d,e,S],[7,v,b,c,a,f,d,e,q],[7,v,b,c,a,f,d,e,Q],[7,v,b,c,a,f,d,e,b3],[7,v,b,c,a,f,d,e,l],[7,v,b,c,a,f,d,e,18446744073709551615],[7,v,b,c,a,a8,d,e],[7,v,b,c,a,a9,d,e],[7,v,b,c,a,g,d,e],[7,v,b,c,a,b1,d,e],[7,v,b,c,a,d,d,e],[7,v,b,c,a,d,18446463698244403455,e],[7,v,b,c,a,d,p,e],[7,v,b,c,a,d,T,e],[7,v,b,c,a,d,R,e]]
def K_196 : List ℕ := [7,v,b,c,a,d,b2,e]
def S_196 : List (List ℕ) := [[7,v,b,c,a,d,e],[7,v,b,c,a,d,e,e],[7,v,b,c,a,d,e,18446744069431296255],[7,v,b,c,a,d,e,S],[7,v,b,c,a,d,e,q],[7,v,b,c,a,d,e,Q],[7,v,b,c,a,d,e,b3],[7,v,b,c,a,d,e,l],[7,v,b,c,a,d,e,18446744073709551615],[7,71777218572845055,b,c,a,H,f,d,e],[7,71777218572845055,b,c,a,f,d,e],[7,72057589759737855,b,c,a,G,f,d,e],[7,72057589759737855,b,c,a,f,d,e],[7,217020518514230019,b,c,a,a1,f,d,e],[7,217020518514230019,b,c,a,f,d,e],[7,361700864190383365,b,c,a,a0,f,d,e],[7,361700864190383365,b,c,a,f,d,e]]
def K_197 : List ℕ := [7,723401728380766730,m,b,c,a,f,d,e]
def S_197 : List (List ℕ) := [[7,723401728380766730,m,b,c,f,d,e],[7,723401728380766730,b,c,a,f,d,e],[7,868082074056920076,m,b,c,a,f,d,e],[7,868082074056920076,m,b,c,f,d,e],[7,868082074056920076,b,c,a,f,d,e],[7,b0,m,b,c,a,f,d,e],[7,b0,m,b,c,a,d,e],[7,b0,m,b,c,f,d,e],[7,b0,m,b,c,d,e],[7,b0,b,c,a,f,d,e],[7,b0,b,c,a,d,e],[7,1085086035472220160,m,b,c,a,f,d,e],[7,1085086035472220160,m,b,c,f,d,e],[7,1085086035472220160,b,c,a,f,d,e],[7,1085102592318504960,m,b,c,a,f,d,e],[7,1085102592318504960,m,b,c,f,d,e],[7,1085102592318504960,b,c,a,f,d,e]]
def K_198 : List ℕ := [7,m,m,b,c,a,f,d,e]
def S_198 : List (List ℕ) := [[7,m,m,b,c,f,d,e],[7,m,r,b,c,a,f,d,e],[7,m,r,b,c,f,d,e],[7,m,r,b,a,f,d,e],[7,m,r,b,f,d,e],[7,m,s,b,c,a,f,d,e],[7,m,s,b,c,f,d,e],[7,m,s,c,a,f,d,e],[7,m,s,c,f,d,e],[7,m,a3,b,c,a,f,d,e],[7,m,a3,b,c,f,d,e],[7,m,K,b,c,a,f,d,e],[7,m,K,b,c,f,d,e],[7,m,I,b,c,a,f,d,e],[7,m,I,b,c,f,d,e],[7,m,O,b,c,a,f,d,e],[7,m,O,b,c,f,d,e],[7,m,z,b,c,a,f,d,e],[7,m,z,b,c,f,d,e]]
def K_199 : List ℕ := [7,m,b,b,c,a,f,d,e]
def S_199 : List (List ℕ) := [[7,m,b,b,c,f,d,e],[7,m,b,12659530246663417775,c,a,f,d,e],[7,m,b,12659530246663417775,c,f,d,e],[7,m,b,L,c,a,f,d,e],[7,m,b,L,c,f,d,e],[7,m,b,J,c,a,f,d,e],[7,m,b,J,c,f,d,e],[7,m,b,A,c,a,f,d,e],[7,m,b,A,c,f,d,e],[7,m,b,P,c,a,f,d,e],[7,m,b,P,c,f,d,e],[7,m,b,c,c,a,f,d,e],[7,m,b,c,c,f,d,e],[7,m,b,c,14974415777481871311,a,f,d,e],[7,m,b,c,14974415777481871311,f,d,e],[7,m,b,c,w,a,f,d,e],[7,m,b,c,w,f,d,e],[7,m,b,c,b4,a,f,d,e],[7,m,b,c,b4,f,d,e],[7,m,b,c,C,a,f,d,e],[7,m,b,c,C,f,d,e]]
def K_200 : List ℕ := [7,m,b,c,B,a,f,d,e]
def S_200 : List (List ℕ) := [[7,m,b,c,B,f,d,e],[7,m,b,c,a,a,f,d,e],[7,m,b,c,a,a0,f,d,e],[7,m,b,c,a,a1,f,d,e],[7,m,b,c,a,G,f,d,e],[7,m,b,c,a,H,f,d,e],[7,m,b,c,a,f,f,d,e],[7,m,b,c,a,f,18379189048491114255,d,e],[7,m,b,c,a,f,a8,d,e],[7,m,b,c,a,f,a9,d,e],[7,m,b,c,a,f,g,d,e],[7,m,b,c,a,f,b1,d,e],[7,m,b,c,a,f,d,d,e],[7,m,b,c,a,f,d,18446479160126672655,e],[7,m,b,c,a,f,d,p,e],[7,m,b,c,a,f,d,T,e],[7,m,b,c,a,f,d,R,e],[7,m,b,c,a,f,d,b2,e],[7,m,b,c,a,f,d,e],[7,m,b,c,a,f,d,e,e],[7,m,b,c,a,f,d,e,18446744069667229455],[7,m,b,c,a,f,d,e,S],[7,m,b,c,a,f,d,e,q],[7,m,b,c,a,f,d,e,Q],[7,m,b,c,a,f,d,e,b3],[7,m,b,c,a,f,d,e,l],[7,m,b,c,a,f,d,e,18446744073709551615],[7,m,b,c,a,g,d,e],[7,m,b,c,a0,f,d,e],[7,m,b,c,a1,f,d,e]]
def K_201 : List ℕ := [7,m,b,c,G,f,d,e]
def S_201 : List (List ℕ) := [[7,m,b,c,H,f,d,e],[7,m,b,c,f,f,d,e],[7,m,b,c,f,18379189048491114255,d,e],[7,m,b,c,f,a8,d,e],[7,m,b,c,f,a9,d,e],[7,m,b,c,f,g,d,e],[7,m,b,c,f,b1,d,e],[7,m,b,c,f,d,d,e],[7,m,b,c,f,d,18446479160126672655,e],[7,m,b,c,f,d,p,e],[7,m,b,c,f,d,T,e],[7,m,b,c,f,d,R,e],[7,m,b,c,f,d,b2,e],[7,m,b,c,f,d,e],[7,m,b,c,f,d,e,e]]
def K_202 : List ℕ := [7,m,b,c,f,d,e,18446744069667229455]
def S_202 : List (List ℕ) := [[7,m,b,c,f,d,e,S],[7,m,b,c,f,d,e,q],[7,m,b,c,f,d,e,Q],[7,m,b,c,f,d,e,b3],[7,m,b,c,f,d,e,l],[7,m,b,c,f,d,e,18446744073709551615],[7,m,b,c,g,d,e],[7,1085102596613472255,b,c,B,a,f,d,e],[7,1085102596613472255,b,c,a,f,d,e],[7,1085367506154029055,b,c,C,a,f,d,e],[7,1085367506154029055,b,c,a,f,d,e],[7,1152657617789587455,b,c,b4,a,f,d,e],[7,1152657617789587455,b,c,a,f,d,e],[7,1229782938247303441,b,c,w,a,f,d,e],[7,1229782938247303441,b,c,a,f,d,e],[7,2459565876494606882,r,b,c,a,f,d,e],[7,2459565876494606882,r,b,a,f,d,e],[7,2459565876494606882,b,c,a,f,d,e]]
def K_203 : List ℕ := [7,3472328296227680304,r,b,c,a,f,d,e]
def S_203 : List (List ℕ) := [[7,3472328296227680304,r,b,a,f,d,e],[7,3472328296227680304,b,c,a,f,d,e],[7,3674993371882992384,r,b,c,a,f,d,e],[7,3674993371882992384,r,b,a,f,d,e],[7,3674993371882992384,b,c,a,f,d,e],[7,3689292520605548544,r,b,c,a,f,d,e],[7,3689292520605548544,r,b,a,f,d,e],[7,3689292520605548544,b,c,a,f,d,e],[7,3689348813882916864,r,b,c,a,f,d,e],[7,3689348813882916864,r,b,a,f,d,e],[7,3689348813882916864,b,c,a,f,d,e],[7,r,r,b,c,a,f,d,e],[7,r,r,b,a,f,d,e],[7,r,s,b,c,a,f,d,e],[7,r,s,b,a,f,d,e],[7,r,s,c,a,f,d,e],[7,r,s,a,f,d,e],[7,r,a3,b,c,a,f,d,e]]
def K_204 : List ℕ := [7,r,a3,b,a,f,d,e]
def S_204 : List (List ℕ) := [[7,r,K,b,c,a,f,d,e],[7,r,K,b,a,f,d,e],[7,r,I,b,c,a,f,d,e],[7,r,I,b,a,f,d,e],[7,r,O,b,c,a,f,d,e],[7,r,O,b,a,f,d,e],[7,r,z,b,c,a,f,d,e],[7,r,z,b,a,f,d,e],[7,r,b,b,c,a,f,d,e],[7,r,b,b,a,f,d,e],[7,r,b,13527612320720337851,c,a,f,d,e],[7,r,b,13527612320720337851,a,f,d,e],[7,r,b,L,c,a,f,d,e],[7,r,b,L,a,f,d,e],[7,r,b,J,c,a,f,d,e],[7,r,b,J,a,f,d,e],[7,r,b,A,c,a,f,d,e],[7,r,b,A,a,f,d,e],[7,r,b,P,c,a,f,d,e],[7,r,b,P,a,f,d,e],[7,r,b,c,c,a,f,d,e]]
def K_205 : List ℕ := [7,r,b,c,w,a,f,d,e]
def S_205 : List (List ℕ) := [[7,r,b,c,b4,a,f,d,e],[7,r,b,c,C,a,f,d,e],[7,r,b,c,B,a,f,d,e],[7,r,b,c,a,a,f,d,e],[7,r,b,c,a,17578661999652631539,f,d,e],[7,r,b,c,a,a0,f,d,e],[7,r,b,c,a,a1,f,d,e],[7,r,b,c,a,G,f,d,e],[7,r,b,c,a,H,f,d,e],[7,r,b,c,a,f,f,d,e],[7,r,b,c,a,f,18389322302273879859,d,e],[7,r,b,c,a,f,a8,d,e],[7,r,b,c,a,f,a9,d,e],[7,r,b,c,a,f,g,d,e],[7,r,b,c,a,f,b1,d,e],[7,r,b,c,a,f,d,d,e],[7,r,b,c,a,f,d,18446518897164104499,e],[7,r,b,c,a,f,d,p,e],[7,r,b,c,a,f,d,T,e],[7,r,b,c,a,f,d,R,e],[7,r,b,c,a,f,d,b2,e],[7,r,b,c,a,f,d,e],[7,r,b,c,a,f,d,e,e],[7,r,b,c,a,f,d,e,18446744070273577779],[7,r,b,c,a,f,d,e,S],[7,r,b,c,a,f,d,e,q],[7,r,b,c,a,f,d,e,Q],[7,r,b,c,a,f,d,e,b3],[7,r,b,c,a,f,d,e,l],[7,r,b,c,a,f,d,e,18446744073709551615],[7,r,b,c,a,g,d,e],[7,r,b,w,a,f,d,e]]
def K_206 : List ℕ := [7,r,b,b4,a,f,d,e]
def S_206 : List (List ℕ) := [[7,r,b,C,a,f,d,e],[7,r,b,B,a,f,d,e],[7,r,b,a,a,f,d,e],[7,r,b,a,17578661999652631539,f,d,e],[7,r,b,a,a0,f,d,e],[7,r,b,a,a1,f,d,e],[7,r,b,a,G,f,d,e],[7,r,b,a,H,f,d,e],[7,r,b,a,f,f,d,e],[7,r,b,a,f,18389322302273879859,d,e],[7,r,b,a,f,a8,d,e],[7,r,b,a,f,a9,d,e],[7,r,b,a,f,g,d,e],[7,r,b,a,f,b1,d,e],[7,r,b,a,f,d,d,e]]
def K_207 : List ℕ := [7,r,b,a,f,d,18446518897164104499,e]
def S_207 : List (List ℕ) := [[7,r,b,a,f,d,p,e],[7,r,b,a,f,d,T,e],[7,r,b,a,f,d,R,e],[7,r,b,a,f,d,b2,e],[7,r,b,a,f,d,e],[7,r,b,a,f,d,e,e],[7,r,b,a,f,d,e,18446744070273577779],[7,r,b,a,f,d,e,S],[7,r,b,a,f,d,e,q],[7,r,b,a,f,d,e,Q],[7,r,b,a,f,d,e,b3],[7,r,b,a,f,d,e,l],[7,r,b,a,f,d,e,18446744073709551615],[7,r,b,a,g,d,e],[7,3689348818177884159,b,P,c,a,f,d,e]]
def K_208 : List ℕ := [7,3689348818177884159,b,c,a,f,d,e]
def S_208 : List (List ℕ) := [[7,3689573991287357439,b,A,c,a,f,d,e],[7,3689573991287357439,b,c,a,f,d,e],[7,3746770586177582079,b,J,c,a,f,d,e],[7,3746770586177582079,b,c,a,f,d,e],[7,4557430888798830399,b,L,c,a,f,d,e],[7,4557430888798830399,b,c,a,f,d,e],[7,4919131752989213764,s,b,c,a,f,d,e],[7,4919131752989213764,s,c,a,f,d,e],[7,4919131752989213764,b,c,a,f,d,e],[7,5787213827046133840,s,b,c,a,f,d,e],[7,5787213827046133840,s,c,a,f,d,e],[7,5787213827046133840,b,c,a,f,d,e],[7,6124988953138320640,s,b,c,a,f,d,e],[7,6124988953138320640,s,c,a,f,d,e],[7,6124988953138320640,b,c,a,f,d,e],[7,6148820867675914240,s,b,c,a,f,d,e],[7,6148820867675914240,s,c,a,f,d,e],[7,6148820867675914240,b,c,a,f,d,e],[7,6148914689804861440,s,b,c,a,f,d,e],[7,6148914689804861440,s,c,a,f,d,e]]
def K_209 : List ℕ := [7,6148914689804861440,b,c,a,f,d,e]
def S_209 : List (List ℕ) := [[7,s,s,b,c,a,f,d,e],[7,s,s,c,a,f,d,e],[7,s,a3,b,c,a,f,d,e],[7,s,a3,c,a,f,d,e],[7,s,K,b,c,a,f,d,e],[7,s,K,c,a,f,d,e],[7,s,I,b,c,a,f,d,e],[7,s,I,c,a,f,d,e],[7,s,O,b,c,a,f,d,e],[7,s,O,c,a,f,d,e],[7,s,z,b,c,a,f,d,e],[7,s,z,c,a,f,d,e],[7,s,b,b,c,a,f,d,e],[7,s,b,L,c,a,f,d,e],[7,s,b,J,c,a,f,d,e],[7,s,b,A,c,a,f,d,e],[7,s,b,P,c,a,f,d,e],[7,s,b,c,c,a,f,d,e],[7,s,b,c,15987178197214944733,a,f,d,e],[7,s,b,c,w,a,f,d,e],[7,s,b,c,b4,a,f,d,e],[7,s,b,c,C,a,f,d,e],[7,s,b,c,B,a,f,d,e],[7,s,b,c,a,a,f,d,e],[7,s,b,c,a,17723342345328784885,f,d,e],[7,s,b,c,a,a0,f,d,e],[7,s,b,c,a,a1,f,d,e]]
def K_210 : List ℕ := [7,s,b,c,a,G,f,d,e]
def S_210 : List (List ℕ) := [[7,s,b,c,a,H,f,d,e],[7,s,b,c,a,f,f,d,e],[7,s,b,c,a,f,18398892597513158485,d,e],[7,s,b,c,a,f,a8,d,e],[7,s,b,c,a,f,a9,d,e],[7,s,b,c,a,f,g,d,e],[7,s,b,c,a,f,b1,d,e],[7,s,b,c,a,f,d,d,e],[7,s,b,c,a,f,d,18446556426588345685,e],[7,s,b,c,a,f,d,p,e],[7,s,b,c,a,f,d,T,e],[7,s,b,c,a,f,d,R,e],[7,s,b,c,a,f,d,b2,e],[7,s,b,c,a,f,d,e],[7,s,b,c,a,f,d,e,e],[7,s,b,c,a,f,d,e,18446744070846240085],[7,s,b,c,a,f,d,e,S],[7,s,b,c,a,f,d,e,q],[7,s,b,c,a,f,d,e,Q],[7,s,b,c,a,f,d,e,b3],[7,s,b,c,a,f,d,e,l],[7,s,b,c,a,f,d,e,18446744073709551615],[7,s,b,c,a,g,d,e],[7,s,L,c,a,f,d,e],[7,s,J,c,a,f,d,e],[7,s,A,c,a,f,d,e],[7,s,P,c,a,f,d,e]]
def K_211 : List ℕ := [7,s,c,c,a,f,d,e]
def S_211 : List (List ℕ) := [[7,s,c,15987178197214944733,a,f,d,e],[7,s,c,w,a,f,d,e],[7,s,c,b4,a,f,d,e],[7,s,c,C,a,f,d,e],[7,s,c,B,a,f,d,e],[7,s,c,a,a,f,d,e],[7,s,c,a,17723342345328784885,f,d,e],[7,s,c,a,a0,f,d,e],[7,s,c,a,a1,f,d,e],[7,s,c,a,G,f,d,e],[7,s,c,a,H,f,d,e],[7,s,c,a,f,f,d,e],[7,s,c,a,f,18398892597513158485,d,e],[7,s,c,a,f,a8,d,e],[7,s,c,a,f,a9,d,e]]
def K_212 : List ℕ := [7,s,c,a,f,g,d,e]
def S_212 : List (List ℕ) := [[7,s,c,a,f,b1,d,e],[7,s,c,a,f,d,d,e],[7,s,c,a,f,d,18446556426588345685,e],[7,s,c,a,f,d,p,e],[7,s,c,a,f,d,T,e],[7,s,c,a,f,d,R,e],[7,s,c,a,f,d,b2,e],[7,s,c,a,f,d,e],[7,s,c,a,f,d,e,e],[7,s,c,a,f,d,e,18446744070846240085],[7,s,c,a,f,d,e,S],[7,s,c,a,f,d,e,q],[7,s,c,a,f,d,e,Q],[7,s,c,a,f,d,e,b3],[7,s,c,a,f,d,e,l]]
def K_213 : List ℕ := [7,s,c,a,f,d,e,18446744073709551615]
def S_213 : List (List ℕ) := [[7,s,c,a,g,d,e],[7,6148914694099828735,z,b,c,a,f,d,e],[7,6148914694099828735,b,c,a,f,d,e],[7,6149102338357723135,O,b,c,a,f,d,e],[7,6149102338357723135,b,c,a,f,d,e],[7,6196766167432910335,I,b,c,a,f,d,e],[7,6196766167432910335,b,c,a,f,d,e],[7,6872316419617283935,K,b,c,a,f,d,e],[7,6872316419617283935,b,c,a,f,d,e],[7,8608480567731124087,a3,b,c,a,f,d,e],[7,8608480567731124087,b,c,a,f,d,e],[7,9259542123273814144,a3,b,c,a,f,d,e],[7,9259542123273814144,K,b,c,a,f,d,e],[7,9259542123273814144,b,L,c,a,f,d,e],[7,9259542123273814144,b,c,a,f,d,e],[7,9799982325021313024,a3,b,c,a,f,d,e],[7,9799982325021313024,I,b,c,a,f,d,e],[7,9799982325021313024,b,J,c,a,f,d,e],[7,9799982325021313024,b,c,a,f,d,e],[7,9838113388281462784,a3,b,c,a,f,d,e],[7,9838113388281462784,O,b,c,a,f,d,e],[7,9838113388281462784,b,A,c,a,f,d,e],[7,9838113388281462784,b,c,a,f,d,e]]
def K_214 : List ℕ := [7,9838263503687778304,a3,b,c,a,f,d,e]
def S_214 : List (List ℕ) := [[7,9838263503687778304,z,b,c,a,f,d,e],[7,9838263503687778304,b,P,c,a,f,d,e],[7,9838263503687778304,b,c,a,f,d,e],[7,a3,a3,b,c,a,f,d,e],[7,a3,K,b,c,a,f,d,e],[7,a3,I,b,c,a,f,d,e],[7,a3,O,b,c,a,f,d,e],[7,a3,z,b,c,a,f,d,e],[7,a3,b,b,c,a,f,d,e],[7,a3,b,L,c,a,f,d,e],[7,a3,b,J,c,a,f,d,e],[7,a3,b,A,c,a,f,d,e],[7,a3,b,P,c,a,f,d,e],[7,a3,b,c,c,a,f,d,e],[7,a3,b,c,w,a,f,d,e],[7,a3,b,c,b4,a,f,d,e],[7,a3,b,c,C,a,f,d,e],[7,a3,b,c,B,a,f,d,e],[7,a3,b,c,a,a,f,d,e],[7,a3,b,c,a,h2,f,d,e],[7,a3,b,c,a,a0,f,d,e],[7,a3,b,c,a,a1,f,d,e],[7,a3,b,c,a,G,f,d,e],[7,a3,b,c,a,H,f,d,e],[7,a3,b,c,a,f,f,d,e],[7,a3,b,c,a,f,18413248040372076424,d,e],[7,a3,b,c,a,f,a8,d,e],[7,a3,b,c,a,f,a9,d,e],[7,a3,b,c,a,f,g,d,e],[7,a3,b,c,a,f,b1,d,e],[7,a3,b,c,a,f,d,d,e],[7,a3,b,c,a,f,d,Z,e],[7,a3,b,c,a,f,d,p,e],[7,a3,b,c,a,f,d,T,e]]
def K_215 : List ℕ := [7,a3,b,c,a,f,d,R,e]
def S_215 : List (List ℕ) := [[7,a3,b,c,a,f,d,b2,e],[7,a3,b,c,a,f,d,e],[7,a3,b,c,a,f,d,e,e],[7,a3,b,c,a,f,d,e,Y],[7,a3,b,c,a,f,d,e,S],[7,a3,b,c,a,f,d,e,q],[7,a3,b,c,a,f,d,e,Q],[7,a3,b,c,a,f,d,e,b3],[7,a3,b,c,a,f,d,e,l],[7,a3,b,c,a,f,d,Y],[7,a3,b,c,a,f,Z,e],[7,a3,b,c,a,g,d,e],[7,a3,b,w,a,f,d,e],[7,a3,c,w,a,f,d,e],[7,11529390970613309440,K,b,c,a,f,d,e],[7,11529390970613309440,I,b,c,a,f,d,e],[7,11529390970613309440,b,c,b4,a,f,d,e],[7,11529390970613309440,b,c,a,f,d,e],[7,h8,K,b,c,a,f,d,e],[7,h8,O,b,c,a,f,d,e],[7,h8,b,c,C,a,f,d,e],[7,h8,b,c,a,f,d,e],[7,11574427651397386240,K,b,c,a,f,d,e],[7,11574427651397386240,z,b,c,a,f,d,e]]
def K_216 : List ℕ := [7,11574427651397386240,b,c,B,a,f,d,e]
def S_216 : List (List ℕ) := [[7,11574427651397386240,b,c,a,f,d,e],[7,K,K,b,c,a,f,d,e],[7,K,I,b,c,a,f,d,e],[7,K,I,c,a,f,d,e],[7,K,O,b,c,a,f,d,e],[7,K,z,b,c,a,f,d,e],[7,K,b,b,c,a,f,d,e],[7,K,b,L,c,a,f,d,e],[7,K,b,L,c,f,d,e],[7,K,b,J,c,a,f,d,e],[7,K,b,A,c,a,f,d,e],[7,K,b,P,c,a,f,d,e],[7,K,b,c,c,a,f,d,e],[7,K,b,c,17072280789786094828,a,f,d,e],[7,K,b,c,w,a,f,d,e],[7,K,b,c,b4,a,f,d,e],[7,K,b,c,C,a,f,d,e],[7,K,b,c,B,a,f,d,e],[7,K,b,c,a,a,f,d,e],[7,K,b,c,a,a0,f,d,e],[7,K,b,c,a,a1,f,d,e],[7,K,b,c,a,G,f,d,e],[7,K,b,c,a,H,f,d,e],[7,K,b,c,a,f,f,d,e],[7,K,b,c,a,f,a6,d,e],[7,K,b,c,a,f,a8,d,e],[7,K,b,c,a,f,a9,d,e],[7,K,b,c,a,f,g,d,e],[7,K,b,c,a,f,b1,d,e],[7,K,b,c,a,f,d,d,e],[7,K,b,c,a,f,d,18446639212082995360,e],[7,K,b,c,a,f,d,p,e]]
def K_217 : List ℕ := [7,K,b,c,a,f,d,T,e]
def S_217 : List (List ℕ) := [[7,K,b,c,a,f,d,R,e],[7,K,b,c,a,f,d,b2,e],[7,K,b,c,a,f,d,e],[7,K,b,c,a,f,d,e,e],[7,K,b,c,a,f,d,e,18446744072109465760],[7,K,b,c,a,f,d,e,S],[7,K,b,c,a,f,d,e,q],[7,K,b,c,a,f,d,e,Q],[7,K,b,c,a,f,d,e,b3],[7,K,b,c,a,f,d,e,l],[7,K,b,c,a,a6,d,e],[7,K,b,c,a,g,d,e],[7,K,b,c,a0,f,d,e],[7,K,c,a,a0,f,d,e],[7,12153149036796881064,b,c,a,a1,f,d,e],[7,12153149036796881064,b,c,a,f,d,e],[7,12249790989299875840,I,b,c,a,f,d,e],[7,12249790989299875840,O,b,c,a,f,d,e],[7,12249790989299875840,b,c,a,G,f,d,e],[7,12249790989299875840,b,c,a,f,d,e],[7,h9,I,b,c,a,f,d,e],[7,h9,z,b,c,a,f,d,e],[7,h9,b,c,a,H,f,d,e],[7,h9,b,c,a,f,d,e]]
def K_218 : List ℕ := [7,I,I,b,c,a,f,d,e]
def S_218 : List (List ℕ) := [[7,I,O,b,c,a,f,d,e],[7,I,z,b,c,a,f,d,e],[7,I,b,b,c,a,f,d,e],[7,I,b,L,c,a,f,d,e],[7,I,b,J,c,a,f,d,e],[7,I,b,J,c,a,d,e],[7,I,b,A,c,a,f,d,e],[7,I,b,P,c,a,f,d,e],[7,I,b,c,c,a,f,d,e],[7,I,b,c,17207390840222969548,a,f,d,e],[7,I,b,c,w,a,f,d,e],[7,I,b,c,b4,a,f,d,e],[7,I,b,c,C,a,f,d,e],[7,I,b,c,B,a,f,d,e],[7,I,b,c,a,a,f,d,e],[7,I,b,c,a,e0,f,d,e],[7,I,b,c,a,a0,f,d,e],[7,I,b,c,a,a1,f,d,e],[7,I,b,c,a,G,f,d,e],[7,I,b,c,a,G,d,e],[7,I,b,c,a,H,f,d,e],[7,I,b,c,a,f,f,d,e],[7,I,b,c,a,f,a8,d,e],[7,I,b,c,a,f,a9,d,e],[7,I,b,c,a,f,g,d,e],[7,I,b,c,a,f,b1,d,e],[7,I,b,c,a,f,d,d,e],[7,I,b,c,a,f,d,18446649520004508160,e],[7,I,b,c,a,f,d,p,e],[7,I,b,c,a,f,d,T,e],[7,I,b,c,a,f,d,R,e],[7,I,b,c,a,f,d,b2,e],[7,I,b,c,a,f,d,e]]
def K_219 : List ℕ := [7,I,b,c,a,f,d,e,e]
def S_219 : List (List ℕ) := [[7,I,b,c,a,f,d,e,18446744072266754560],[7,I,b,c,a,f,d,e,S],[7,I,b,c,a,f,d,e,q],[7,I,b,c,a,f,d,e,Q],[7,I,b,c,a,f,d,e,b3],[7,I,b,c,a,f,d,e,l],[7,I,b,c,a,a8,d,e],[7,I,b,c,a,g,d,e],[7,I,c,a,f,a8,d,e],[7,12288259087233755784,b,c,a,f,a9,d,e],[7,12288259087233755784,b,c,a,f,d,e],[7,i,b,c,a,f,g,d,e],[7,i,b,c,a,f,d,e],[7,i,b,c,a,g,d,e],[7,i,c,a,f,g,d,e],[7,i,c,a,f,d,e],[7,i,c,a,g,d,e],[7,12297641732488560640,O,b,c,a,f,d,e],[7,12297641732488560640,z,b,c,a,f,d,e],[7,12297641732488560640,b,c,a,f,b1,d,e],[7,12297641732488560640,b,c,a,f,d,e]]
def K_220 : List ℕ := [7,O,O,b,c,a,f,d,e]
def S_220 : List (List ℕ) := [[7,O,z,b,c,a,f,d,e],[7,O,b,b,c,a,f,d,e],[7,O,b,L,c,a,f,d,e],[7,O,b,J,c,a,f,d,e],[7,O,b,A,c,a,f,d,e],[7,O,b,A,c,a,f,e],[7,O,b,P,c,a,f,d,e],[7,O,b,c,c,a,f,d,e],[7,O,b,c,17216923606038006988,a,f,d,e],[7,O,b,c,w,a,f,d,e],[7,O,b,c,b4,a,f,d,e],[7,O,b,c,C,a,f,d,e],[7,O,b,c,B,a,f,d,e],[7,O,b,c,a,a,f,d,e],[7,O,b,c,a,18085032171453214960,f,d,e],[7,O,b,c,a,a0,f,d,e],[7,O,b,c,a,a1,f,d,e],[7,O,b,c,a,G,f,d,e],[7,O,b,c,a,H,f,d,e],[7,O,b,c,a,f,f,d,e],[7,O,b,c,a,f,18422817605466914560,d,e],[7,O,b,c,a,f,a8,d,e],[7,O,b,c,a,f,a9,d,e],[7,O,b,c,a,f,g,d,e],[7,O,b,c,a,f,b1,d,e],[7,O,b,c,a,f,d,d,e],[7,O,b,c,a,f,d,p,e],[7,O,b,c,a,f,d,T,e],[7,O,b,c,a,f,d,R,e],[7,O,b,c,a,f,d,b2,e],[7,O,b,c,a,f,d,e],[7,O,b,c,a,f,d,e,e],[7,O,b,c,a,f,d,e,18446744072277852160]]
def K_221 : List ℕ := [7,O,b,c,a,f,d,e,S]
def S_221 : List (List ℕ) := [[7,O,b,c,a,f,d,e,q],[7,O,b,c,a,f,d,e,Q],[7,O,b,c,a,f,d,e,b3],[7,O,b,c,a,f,d,e,l],[7,O,b,c,a,f,p,e],[7,O,b,c,a,g,d,e],[7,O,c,a,f,d,p,e],[7,12297791853048793224,b,c,a,f,d,T,e],[7,12297791853048793224,b,c,a,f,d,e],[7,12297818344407081120,b,c,a,f,d,R,e],[7,12297818344407081120,b,c,a,f,d,e],[7,12297828652328593920,b,c,a,f,d,b2,e],[7,12297828652328593920,b,c,a,f,d,e],[7,z,z,b,c,a,f,d,e],[7,z,b,b,c,a,f,d,e],[7,z,b,L,c,a,f,d,e],[7,z,b,J,c,a,f,d,e],[7,z,b,A,c,a,f,d,e],[7,z,b,P,c,a,f,d],[7,z,b,P,c,a,f,d,e],[7,z,b,c,c,a,f,d,e],[7,z,b,c,n,a,f,d,e],[7,z,b,c,w,a,f,d,e],[7,z,b,c,b4,a,f,d,e],[7,z,b,c,C,a,f,d,e],[7,z,b,c,B,a,f,d]]
def K_222 : List ℕ := [7,z,b,c,B,a,f,d,e]
def S_222 : List (List ℕ) := [[7,z,b,c,a,a,f,d,e],[7,z,b,c,a,e6,f,d,e],[7,z,b,c,a,a0,f,d,e],[7,z,b,c,a,a1,f,d,e],[7,z,b,c,a,G,f,d,e],[7,z,b,c,a,H,f,d,e],[7,z,b,c,a,f,f,d,e],[7,z,b,c,a,f,18422818335600213760,d,e],[7,z,b,c,a,f,a8,d,e],[7,z,b,c,a,f,a9,d,e],[7,z,b,c,a,f,g,d,e],[7,z,b,c,a,f,b1,d,e],[7,z,b,c,a,f,d,d,e],[7,z,b,c,a,f,d,V,e],[7,z,b,c,a,f,d,p,e],[7,z,b,c,a,f,d,T,e],[7,z,b,c,a,f,d,R,e],[7,z,b,c,a,f,d,b2,e],[7,z,b,c,a,f,d,e],[7,z,b,c,a,f,d,e,e],[7,z,b,c,a,f,d,e,S],[7,z,b,c,a,f,d,e,q],[7,z,b,c,a,f,d,e,Q],[7,z,b,c,a,f,d,e,b3],[7,z,b,c,a,f,d,e,l],[7,z,b,c,a,f,d,S],[7,z,b,c,a,f,d,l],[7,z,b,c,a,f,V,e],[7,z,b,c,a,g,d,e]]
def K_223 : List ℕ := [7,z,b,n,a,f,d,e]
def S_223 : List (List ℕ) := [[7,z,c,a,f,d,e,S],[7,f2,b,c,a,f,d,e],[7,f2,b,c,a,f,d,e,q],[7,12297829382304604320,b,c,a,f,d,e],[7,12297829382304604320,b,c,a,f,d,e,Q],[7,12297829382461893120,b,c,a,f,d,e],[7,12297829382461893120,b,c,a,f,d,e,b3],[7,g6,b,c,a,f,d,e],[7,g6,b,c,a,f,d,e,l],[7,b,b,b,c,a,f,d,e],[7,b,b,L,c,a,f,d,e],[7,b,b,J,c,a,f,d,e],[7,b,b,A,c,a,f,d,e],[7,b,b,P,c,a,f,d,e],[7,b,b,c,c,a,f,d,e],[7,b,b,c,w,a,f,d,e],[7,b,b,c,b4,a,f,d,e],[7,b,b,c,C,a,f,d,e],[7,b,b,c,B,a,f,d,e],[7,b,b,c,a,a,f,d,e],[7,b,b,c,a,a0,f,d,e],[7,b,b,c,a,a1,f,d,e],[7,b,b,c,a,G,f,d,e],[7,b,b,c,a,H,f,d,e],[7,b,b,c,a,f,f,d,e],[7,b,b,c,a,f,a8,d,e],[7,b,b,c,a,f,a9,d,e],[7,b,b,c,a,f,g,d,e],[7,b,b,c,a,f,b1,d,e]]
def K_224 : List ℕ := [7,b,b,c,a,f,d,d,e]
def S_224 : List (List ℕ) := [[7,b,b,c,a,f,d,p,e],[7,b,b,c,a,f,d,T,e],[7,b,b,c,a,f,d,R,e],[7,b,b,c,a,f,d,b2,e],[7,b,b,c,a,f,d,e],[7,b,b,c,a,f,d,e,e],[7,b,b,c,a,f,d,e,S],[7,b,b,c,a,f,d,e,q],[7,b,b,c,a,f,d,e,Q],[7,b,b,c,a,f,d,e,b3],[7,b,b,c,a,f,d,e,l],[7,b,b,c,a,g,d,e],[7,b,12297829383904690175,c,a,f,d,e],[7,b,12297923206033637375,c,a,f,d,e],[7,b,12321755120571230975,c,a,f,d,e],[7,b,12659530246663417775,c,a,f,d,e],[7,b,13527612320720337851,c,a,f,d,e],[7,b,13835269164735971328,L,c,a,f,d,e],[7,b,13835269164735971328,J,c,a,f,d,e],[7,b,13835269164735971328,c,b4,a,f,d,e],[7,b,13835269164735971328,c,a,f,d,e],[7,b,13889101254044418048,L,c,a,f,d,e],[7,b,13889101254044418048,A,c,a,f,d,e],[7,b,13889101254044418048,c,C,a,f,d,e]]
def K_225 : List ℕ := [7,b,13889101254044418048,c,a,f,d,e]
def S_225 : List (List ℕ) := [[7,b,i2,L,c,a,f,d,e],[7,b,i2,P,c,a,f,d,e],[7,b,i2,c,B,a,f,d,e],[7,b,i2,c,a,f,d,e],[7,b,L,L,c,a,f,d,e],[7,b,L,J,c,a,f,d,e],[7,b,L,J,a,f,d,e],[7,b,L,A,c,a,f,d,e],[7,b,L,P,c,a,f,d,e],[7,b,L,c,c,a,f,d,e],[7,b,L,c,16927600444109941482,a,f,d,e],[7,b,L,c,w,a,f,d,e],[7,b,L,c,b4,a,f,d,e],[7,b,L,c,C,a,f,d,e],[7,b,L,c,B,a,f,d,e],[7,b,L,c,a,a,f,d,e],[7,b,L,c,a,a0,f,d,e],[7,b,L,c,a,a1,f,d,e],[7,b,L,c,a,G,f,d,e],[7,b,L,c,a,H,f,d,e],[7,b,L,c,a,f,f,d,e],[7,b,L,c,a,f,a8,d,e],[7,b,L,c,a,f,a7,d,e],[7,b,L,c,a,f,a9,d,e],[7,b,L,c,a,f,g,d,e],[7,b,L,c,a,f,b1,d,e],[7,b,L,c,a,f,d,d,e],[7,b,L,c,a,f,d,p,e],[7,b,L,c,a,f,d,18446674533894045888,e],[7,b,L,c,a,f,d,T,e],[7,b,L,c,a,f,d,R,e],[7,b,L,c,a,f,d,b2,e],[7,b,L,c,a,f,d,e]]
def K_226 : List ℕ := [7,b,L,c,a,f,d,e,e]
def S_226 : List (List ℕ) := [[7,b,L,c,a,f,d,e,S],[7,b,L,c,a,f,d,e,18446744072648442048],[7,b,L,c,a,f,d,e,q],[7,b,L,c,a,f,d,e,Q],[7,b,L,c,a,f,d,e,b3],[7,b,L,c,a,f,d,e,l],[7,b,L,c,a,a7,d,e],[7,b,L,c,a,g,d,e],[7,b,L,c,a1,f,d,e],[7,b,L,a,a1,f,d,e],[7,b,14468034567615334600,c,a,a0,f,d,e],[7,b,14468034567615334600,c,a,f,d,e],[7,b,i0,J,c,a,f,d,e],[7,b,i0,A,c,a,f,d,e],[7,b,i0,c,a,G,f,d,e],[7,b,i0,c,a,f,d,e],[7,b,14699973484109365248,J,c,a,f,d,e],[7,b,14699973484109365248,P,c,a,f,d,e],[7,b,14699973484109365248,c,a,H,f,d,e],[7,b,14699973484109365248,c,a,f,d,e],[7,b,J,J,c,a,f,d,e],[7,b,J,A,c,a,f,d,e],[7,b,J,P,c,a,f,d,e],[7,b,J,c,c,a,f,d,e],[7,b,J,c,17197820544983690922,a,f,d,e],[7,b,J,c,w,a,f,d,e]]
def K_227 : List ℕ := [7,b,J,c,b4,a,f,d,e]
def S_227 : List (List ℕ) := [[7,b,J,c,C,a,f,d,e],[7,b,J,c,B,a,f,d,e],[7,b,J,c,a,a,f,d,e],[7,b,J,c,a,a0,f,d,e],[7,b,J,c,a,d9,f,d,e],[7,b,J,c,a,a1,f,d,e],[7,b,J,c,a,G,f,d,e],[7,b,J,c,a,H,f,d,e],[7,b,J,c,a,H,d,e],[7,b,J,c,a,f,f,d,e],[7,b,J,c,a,f,a8,d,e],[7,b,J,c,a,f,a9,d,e],[7,b,J,c,a,f,g,d,e],[7,b,J,c,a,f,b1,d,e],[7,b,J,c,a,f,d,d,e],[7,b,J,c,a,f,d,p,e],[7,b,J,c,a,f,d,18446686903399861248,e],[7,b,J,c,a,f,d,T,e],[7,b,J,c,a,f,d,R,e],[7,b,J,c,a,f,d,b2,e],[7,b,J,c,a,f,d,e],[7,b,J,c,a,f,d,e,e],[7,b,J,c,a,f,d,e,S],[7,b,J,c,a,f,d,e,18446744072837188608],[7,b,J,c,a,f,d,e,q],[7,b,J,c,a,f,d,e,Q],[7,b,J,c,a,f,d,e,b3],[7,b,J,c,a,f,d,e,l],[7,b,J,c,a,a9,d,e],[7,b,J,c,a,g,d,e]]
def K_228 : List ℕ := [7,b,J,a,f,a9,d,e]
def S_228 : List (List ℕ) := [[7,b,14738254668489084040,c,a,f,a8,d,e],[7,b,14738254668489084040,c,a,f,d,e],[7,b,h,c,a,f,g,d,e],[7,b,h,c,a,f,d,e],[7,b,h,c,a,g,d,e],[7,b,h,a,f,g,d,e],[7,b,h,a,f,d,e],[7,b,h,a,g,d,e],[7,b,14757170078986272768,A,c,a,f,d,e],[7,b,14757170078986272768,P,c,a,f,d,e],[7,b,14757170078986272768,c,a,f,b1,d,e],[7,b,14757170078986272768,c,a,f,d,e],[7,b,A,A,c,a,f,d,e],[7,b,A,P,c,a,f,d,e],[7,b,A,c,c,a,f,d,e],[7,b,A,c,o,a,f,d,e],[7,b,A,c,w,a,f,d,e],[7,b,A,c,b4,a,f,d,e],[7,b,A,c,C,a,f,d,e],[7,b,A,c,C,a,f,e],[7,b,A,c,B,a,f,d,e],[7,b,A,c,a,a,f,d,e],[7,b,A,c,a,a0,f,d,e],[7,b,A,c,a,e7,f,d,e]]
def K_229 : List ℕ := [7,b,A,c,a,a1,f,d,e]
def S_229 : List (List ℕ) := [[7,b,A,c,a,G,f,d,e],[7,b,A,c,a,H,f,d,e],[7,b,A,c,a,f,f,d,e],[7,b,A,c,a,f,a8,d,e],[7,b,A,c,a,f,18432387754677305088,d,e],[7,b,A,c,a,f,a9,d,e],[7,b,A,c,a,f,g,d,e],[7,b,A,c,a,f,b1,d,e],[7,b,A,c,a,f,d,d,e],[7,b,A,c,a,f,d,p,e],[7,b,A,c,a,f,d,T,e],[7,b,A,c,a,f,d,R,e],[7,b,A,c,a,f,d,b2,e],[7,b,A,c,a,f,d,e],[7,b,A,c,a,f,d,e,e],[7,b,A,c,a,f,d,e,S],[7,b,A,c,a,f,d,e,U],[7,b,A,c,a,f,d,e,q],[7,b,A,c,a,f,d,e,Q],[7,b,A,c,a,f,d,e,b3],[7,b,A,c,a,f,d,e,l],[7,b,A,c,a,f,d,U],[7,b,A,c,a,f,T,e],[7,b,A,c,a,f,e,l],[7,b,A,c,a,g,d,e],[7,b,A,a,f,d,T,e],[7,b,f3,c,a,f,d,p,e]]
def K_230 : List ℕ := [7,b,f3,c,a,f,d,e]
def S_230 : List (List ℕ) := [[7,b,14757382013288497344,c,a,f,d,R,e],[7,b,14757382013288497344,c,a,f,d,e],[7,b,14757394382794312704,c,a,f,d,b2,e],[7,b,14757394382794312704,c,a,f,d,e],[7,b,P,P,c,a,f,d,e],[7,b,P,c,c,a,f,d,e],[7,b,P,c,17216961134316923562,a,f,d,e],[7,b,P,c,w,a,f,d,e],[7,b,P,c,b4,a,f,d,e],[7,b,P,c,C,a,f,d,e],[7,b,P,c,B,a,f,d,e],[7,b,P,c,a,a,f,d,e],[7,b,P,c,a,a0,f,d,e],[7,b,P,c,a,18229723554993205488,f,d,e],[7,b,P,c,a,a1,f,d,e],[7,b,P,c,a,G,f,d,e],[7,b,P,c,a,H,f,d,e],[7,b,P,c,a,f,f,d,e],[7,b,P,c,a,f,a8,d,e],[7,b,P,c,a,f,18432388630837264128,d,e],[7,b,P,c,a,f,a9,d,e],[7,b,P,c,a,f,g,d,e],[7,b,P,c,a,f,b1,d,e],[7,b,P,c,a,f,d,d,e],[7,b,P,c,a,f,d,p,e],[7,b,P,c,a,f,d,18446687779573137408,e],[7,b,P,c,a,f,d,T,e],[7,b,P,c,a,f,d,R,e],[7,b,P,c,a,f,d,b2,e],[7,b,P,c,a,f,d,e],[7,b,P,c,a,f,d,e,e],[7,b,P,c,a,f,d,e,S]]
def K_231 : List ℕ := [7,b,P,c,a,f,d,e,q]
def S_231 : List (List ℕ) := [[7,b,P,c,a,f,d,e,Q],[7,b,P,c,a,f,d,e,b3],[7,b,P,c,a,f,d,e,l],[7,b,P,c,a,f,d,q],[7,b,P,c,a,g,d,e],[7,b,P,a,f,d,e,q],[7,b,14757395257822316680,c,a,f,d,e],[7,b,14757395257822316680,c,a,f,d,e,S],[7,b,14757395258765525184,c,a,f,d,e],[7,b,14757395258765525184,c,a,f,d,e,Q],[7,b,14757395258954271744,c,a,f,d,e],[7,b,14757395258954271744,c,a,f,d,e,b3],[7,b,g7,c,a,f,d,e],[7,b,g7,c,a,f,d,e,l],[7,b,c,c,c,a,f,d,e],[7,b,c,c,w,a,f,d,e],[7,b,c,c,b4,a,f,d,e],[7,b,c,c,C,a,f,d,e],[7,b,c,c,B,a,f,d,e],[7,b,c,c,a,a,f,d,e],[7,b,c,c,a,a0,f,d,e],[7,b,c,c,a,a1,f,d,e],[7,b,c,c,a,G,f,d,e],[7,b,c,c,a,H,f,d,e],[7,b,c,c,a,f,f,d,e],[7,b,c,c,a,f,a8,d,e]]
def K_232 : List ℕ := [7,b,c,c,a,f,a9,d,e]
def S_232 : List (List ℕ) := [[7,b,c,c,a,f,g,d,e],[7,b,c,c,a,f,b1,d,e],[7,b,c,c,a,f,d,d,e],[7,b,c,c,a,f,d,p,e],[7,b,c,c,a,f,d,T,e],[7,b,c,c,a,f,d,R,e],[7,b,c,c,a,f,d,b2,e],[7,b,c,c,a,f,d,e],[7,b,c,c,a,f,d,e,e],[7,b,c,c,a,f,d,e,S],[7,b,c,c,a,f,d,e,q],[7,b,c,c,a,f,d,e,Q],[7,b,c,c,a,f,d,e,b3],[7,b,c,c,a,f,d,e,l],[7,b,c,c,a,g,d,e],[7,b,c,14757395259826634751,a,f,d,e],[7,b,c,14757451553104003071,a,f,d,e],[7,b,c,14771750701826559231,a,f,d,e],[7,b,c,14974415777481871311,a,f,d,e],[7,b,c,15987178197214944733,a,f,d,e],[7,b,c,D,w,a,f,d,e],[7,b,c,D,w,f,d,e],[7,b,c,D,a,f,d,e]]
def K_233 : List ℕ := [7,b,c,D,f,d,e]
def S_233 : List (List ℕ) := [[7,b,c,16927600444109941482,a,f,d,e],[7,b,c,17072280789786094828,a,f,d,e],[7,b,c,a2,w,a,f,d,e],[7,b,c,a2,w,a,d,e],[7,b,c,a2,a,f,d,e],[7,b,c,a2,a,d,e],[7,b,c,17197820544983690922,a,f,d,e],[7,b,c,17207390840222969548,a,f,d,e],[7,b,c,E,w,a,f,d,e],[7,b,c,E,w,a,f,e],[7,b,c,E,a,f,d,e],[7,b,c,E,a,f,e],[7,b,c,o,a,f,d,e],[7,b,c,17216923606038006988,a,f,d,e],[7,b,c,F,w,a,f,d],[7,b,c,F,w,a,f,d,e],[7,b,c,F,a,f,d]]
def K_234 : List ℕ := [7,b,c,F,a,f,d,e]
def S_234 : List (List ℕ) := [[7,b,c,17216961134316923562,a,f,d,e],[7,b,c,n,a,f,d,e],[7,b,c,w,w,a,f,d,e],[7,b,c,w,b4,a,f,d,e],[7,b,c,w,C,a,f,d,e],[7,b,c,w,B,a,f,d,e],[7,b,c,w,a,a,f,d,e],[7,b,c,w,a,a0,f,d,e],[7,b,c,w,a,a1,f,d,e],[7,b,c,w,a,18374403900871474942,f,d,e],[7,b,c,w,a,G,f,d,e],[7,b,c,w,a,H,f,d,e],[7,b,c,w,a,f,f,d,e],[7,b,c,w,a,f,a8,d,e],[7,b,c,w,a,f,a9,d,e],[7,b,c,w,a,f,18441958926089912302,d,e],[7,b,c,w,a,f,g,d,e],[7,b,c,w,a,f,b1,d,e],[7,b,c,w,a,f,d,d,e],[7,b,c,w,a,f,d,p,e],[7,b,c,w,a,f,d,T,e],[7,b,c,w,a,f,d,18446725308997431022,e],[7,b,c,w,a,f,d,R,e],[7,b,c,w,a,f,d,b2,e],[7,b,c,w,a,f,d,e],[7,b,c,w,a,f,d,e,e],[7,b,c,w,a,f,d,e,S],[7,b,c,w,a,f,d,e,q],[7,b,c,w,a,f,d,e,18446744073423220462],[7,b,c,w,a,f,d,e,Q],[7,b,c,w,a,f,d,e,b3],[7,b,c,w,a,f,d,e,l]]
def K_235 : List ℕ := [7,b,c,w,a,g,d,e]
def S_235 : List (List ℕ) := [[7,b,c,17293822573129236480,b4,a,f,d,e],[7,b,c,17293822573129236480,C,a,f,d,e],[7,b,c,17293822573129236480,a,G,f,d,e],[7,b,c,17293822573129236480,a,f,d,e],[7,b,c,17294086451893370880,b4,a,f,d,e],[7,b,c,17294086451893370880,B,a,f,d,e],[7,b,c,17294086451893370880,a,H,f,d,e],[7,b,c,17294086451893370880,a,f,d,e],[7,b,c,b4,b4,a,f,d,e],[7,b,c,b4,C,a,f,d,e],[7,b,c,b4,B,a,f,d,e],[7,b,c,b4,a,a,f,d,e],[7,b,c,b4,a,18062524867779689130,f,d,e],[7,b,c,b4,a,a0,f,d,e],[7,b,c,b4,a,18216212550151634124,f,d,e],[7,b,c,b4,a,a1,f,d,e],[7,b,c,b4,a,G,f,d,e],[7,b,c,b4,a,H,f,d,e],[7,b,c,b4,a,f,f,d,e],[7,b,c,b4,a,f,a8,d,e],[7,b,c,b4,a,f,a9,d,e],[7,b,c,b4,a,f,g,d,e],[7,b,c,b4,a,f,b1,d,e],[7,b,c,b4,a,f,d,d,e],[7,b,c,b4,a,f,d,p,e],[7,b,c,b4,a,f,d,T,e],[7,b,c,b4,a,f,d,18446726485818470400,e],[7,b,c,b4,a,f,d,R,e],[7,b,c,b4,a,f,d,b2,e],[7,b,c,b4,a,f,d,e],[7,b,c,b4,a,f,d,e,e],[7,b,c,b4,a,f,d,e,S]]
def K_236 : List ℕ := [7,b,c,b4,a,f,d,e,q]
def S_236 : List (List ℕ) := [[7,b,c,b4,a,f,d,e,18446744073441177600],[7,b,c,b4,a,f,d,e,Q],[7,b,c,b4,a,f,d,e,b3],[7,b,c,b4,a,f,d,e,l],[7,b,c,b4,a,g,d,e],[7,b,c,b4,f,g,d,e],[7,b,c,17339123139398922400,a,f,a8,d,e],[7,b,c,17339123139398922400,a,f,d,e],[7,b,c,17348130476094714048,a,f,a9,d,e],[7,b,c,17348130476094714048,a,f,d,e],[7,b,c,17361376563513262080,C,a,f,d,e],[7,b,c,17361376563513262080,B,a,f,d,e],[7,b,c,17361376563513262080,a,f,b1,d,e],[7,b,c,17361376563513262080,a,f,d,e],[7,b,c,C,C,a,f,d,e],[7,b,c,C,B,a,f,d,e],[7,b,c,C,a,a,f,d,e],[7,b,c,C,a,18084954904991541930,f,d,e],[7,b,c,C,a,a0,f,d,e],[7,b,c,C,a,18229670572478745804,f,d,e],[7,b,c,C,a,a1,f,d,e],[7,b,c,C,a,G,f,d,e],[7,b,c,C,a,G,f,e],[7,b,c,C,a,H,f,d,e],[7,b,c,C,a,f,f,d,e],[7,b,c,C,a,f,a8,d,e],[7,b,c,C,a,f,a9,d,e]]
def K_237 : List ℕ := [7,b,c,C,a,f,a5,d,e]
def S_237 : List (List ℕ) := [[7,b,c,C,a,f,g,d,e],[7,b,c,C,a,f,b1,d,e],[7,b,c,C,a,f,d,d,e],[7,b,c,C,a,f,d,p,e],[7,b,c,C,a,f,d,T,e],[7,b,c,C,a,f,d,R,e],[7,b,c,C,a,f,d,b2,e],[7,b,c,C,a,f,d,e],[7,b,c,C,a,f,d,e,e],[7,b,c,C,a,f,d,e,S],[7,b,c,C,a,f,d,e,q],[7,b,c,C,a,f,d,e,y],[7,b,c,C,a,f,d,e,Q],[7,b,c,C,a,f,d,e,b3],[7,b,c,C,a,f,d,e,l],[7,b,c,C,a,f,d,y],[7,b,c,C,a,f,p,e],[7,b,c,C,a,f,R,e],[7,b,c,C,a,a5,d,e],[7,b,c,C,a,g,d,e],[7,b,c,C,f,d,R,e],[7,b,c,17361553176610775200,a,f,d,p,e],[7,b,c,17361553176610775200,a,f,d,e],[7,b,c,b8,a,f,d,T,e]]
def K_238 : List ℕ := [7,b,c,b8,a,f,d,e]
def S_238 : List (List ℕ) := [[7,b,c,17361640450346250240,a,f,d,b2,e],[7,b,c,17361640450346250240,a,f,d,e],[7,b,c,B,B,a,f,d,e],[7,b,c,B,a,a,f,d,e],[7,b,c,B,a,18085043208171727530,f,d,e],[7,b,c,B,a,a0,f,d,e],[7,b,c,B,a,18229723554386857164,f,d,e],[7,b,c,B,a,a1,f,d,e],[7,b,c,B,a,G,f,d,e],[7,b,c,B,a,H,f,d],[7,b,c,B,a,H,f,d,e],[7,b,c,B,a,f,f,d,e],[7,b,c,B,a,f,a8,d,e],[7,b,c,B,a,f,a9,d,e],[7,b,c,B,a,f,a4,d,e],[7,b,c,B,a,f,g,d,e],[7,b,c,B,a,f,b1,d,e],[7,b,c,B,a,f,d,d,e],[7,b,c,B,a,f,d,p,e],[7,b,c,B,a,f,d,T,e],[7,b,c,B,a,f,d,x,e],[7,b,c,B,a,f,d,R,e],[7,b,c,B,a,f,d,b2,e],[7,b,c,B,a,f,d,e],[7,b,c,B,a,f,d,e,e],[7,b,c,B,a,f,d,e,S],[7,b,c,B,a,f,d,e,q],[7,b,c,B,a,f,d,e,Q],[7,b,c,B,a,f,d,e,b3],[7,b,c,B,a,f,d,e,l],[7,b,c,B,a,f,d,q]]
def K_239 : List ℕ := [7,b,c,B,a,f,d,Q]
def S_239 : List (List ℕ) := [[7,b,c,B,a,f,x,e],[7,b,c,B,a,a4,d,e],[7,b,c,B,a,g,d,e],[7,b,c,B,f,d,e,Q],[7,b,c,b7,a,f,d,e],[7,b,c,b7,a,f,d,e,S],[7,b,c,17361641480329937088,a,f,d,e],[7,b,c,17361641480329937088,a,f,d,e,q],[7,b,c,17361641481122672640,a,f,d,e],[7,b,c,17361641481122672640,a,f,d,e,b3],[7,b,c,b5,a,f,d,e],[7,b,c,b5,a,f,d,e,l],[7,b,c,a,a,a,f,d,e],[7,b,c,a,a,a0,f,d,e],[7,b,c,a,a,a1,f,d,e],[7,b,c,a,a,G,f,d,e],[7,b,c,a,a,H,f,d,e],[7,b,c,a,a,f,f,d,e],[7,b,c,a,a,f,a8,d,e],[7,b,c,a,a,f,a9,d,e],[7,b,c,a,a,f,g,d,e],[7,b,c,a,a,f,b1,d,e],[7,b,c,a,a,f,d,d,e],[7,b,c,a,a,f,d,p,e]]
def K_240 : List ℕ := [7,b,c,a,a,f,d,T,e]
def S_240 : List (List ℕ) := [[7,b,c,a,a,f,d,R,e],[7,b,c,a,a,f,d,b2,e],[7,b,c,a,a,f,d,e],[7,b,c,a,a,f,d,e,e],[7,b,c,a,a,f,d,e,S],[7,b,c,a,a,f,d,e,q],[7,b,c,a,a,f,d,e,Q],[7,b,c,a,a,f,d,e,b3],[7,b,c,a,a,f,d,e,l],[7,b,c,a,a,g,d,e],[7,b,c,a,17361641481391046655,f,d,e],[7,b,c,a,17361658038237331455,f,d,e],[7,b,c,a,b9,f,d,e],[7,b,c,a,b9,d,e],[7,b,c,a,17578661999652631539,f,d,e],[7,b,c,a,17723342345328784885,f,d,e],[7,b,c,a,h2,f,d,e],[7,b,c,a,18014673391583296000,a0,f,d,e],[7,b,c,a,18014673391583296000,f,d,e],[7,b,c,a,18062524867779689130,f,d,e]]
def K_241 : List ℕ := [7,b,c,a,e0,f,d,e]
def S_241 : List (List ℕ) := [[7,b,c,a,18084767257870336000,a0,f,d,e],[7,b,c,a,18084767257870336000,f,d,e],[7,b,c,a,18084954904991541930,f,d,e],[7,b,c,a,18085032171453214960,f,d,e],[7,b,c,a,W,a0,f,d],[7,b,c,a,W,a0,f,d,e],[7,b,c,a,W,f,d],[7,b,c,a,W,f,d,e],[7,b,c,a,18085043208171727530,f,d,e],[7,b,c,a,e6,f,d,e],[7,b,c,a,a0,a0,f,d,e],[7,b,c,a,a0,a1,f,d,e],[7,b,c,a,a0,18374403900871474942,f,d,e],[7,b,c,a,a0,G,f,d,e],[7,b,c,a,a0,H,f,d,e],[7,b,c,a,a0,f,f,d,e],[7,b,c,a,a0,f,a8,d,e],[7,b,c,a,a0,f,a9,d,e],[7,b,c,a,a0,f,g,d,e],[7,b,c,a,a0,f,d0,d,e],[7,b,c,a,a0,f,b1,d,e],[7,b,c,a,a0,f,d,d,e],[7,b,c,a,a0,f,d,p,e],[7,b,c,a,a0,f,d,T,e]]
def K_242 : List ℕ := [7,b,c,a,a0,f,d,R,e]
def S_242 : List (List ℕ) := [[7,b,c,a,a0,f,d,18446738554676574970,e],[7,b,c,a,a0,f,d,b2,e],[7,b,c,a,a0,f,d,e],[7,b,c,a,a0,f,d,e,e],[7,b,c,a,a0,f,d,e,S],[7,b,c,a,a0,f,d,e,q],[7,b,c,a,a0,f,d,e,Q],[7,b,c,a,a0,f,d,e,18446744073625336570],[7,b,c,a,a0,f,d,e,b3],[7,b,c,a,a0,f,d,e,l],[7,b,c,a,a0,g,d,e],[7,b,c,a,18158790778715962368,a1,f,d,e],[7,b,c,a,18158790778715962368,f,d,e],[7,b,c,a,18216212550151634124,f,d,e],[7,b,c,a,d9,f,d,e],[7,b,c,a,X,a1,f,d,e],[7,b,c,a,X,a1,f,e],[7,b,c,a,X,f,d,e],[7,b,c,a,X,f,e],[7,b,c,a,18229670572478745804,f,d,e],[7,b,c,a,e7,f,d,e]]
def K_243 : List ℕ := [7,b,c,a,18229723550950883328,a1,f,d,e]
def S_243 : List (List ℕ) := [[7,b,c,a,18229723550950883328,f,d,e],[7,b,c,a,18229723554386857164,f,d,e],[7,b,c,a,18229723554993205488,f,d,e],[7,b,c,a,a1,a1,f,d,e],[7,b,c,a,a1,18374403900871474942,f,d,e],[7,b,c,a,a1,G,f,d,e],[7,b,c,a,a1,H,f,d,e],[7,b,c,a,a1,f,f,d,e],[7,b,c,a,a1,f,a8,d,e],[7,b,c,a,a1,f,a9,d,e],[7,b,c,a,a1,f,g,d,e],[7,b,c,a,a1,f,d1,d,e],[7,b,c,a,a1,f,b1,d,e],[7,b,c,a,a1,f,d,d,e],[7,b,c,a,a1,f,d,p,e],[7,b,c,a,a1,f,d,T,e],[7,b,c,a,a1,f,d,R,e],[7,b,c,a,a1,f,d,18446740762289765628,e],[7,b,c,a,a1,f,d,b2,e],[7,b,c,a,a1,f,d,e],[7,b,c,a,a1,f,d,e,e],[7,b,c,a,a1,f,d,e,S],[7,b,c,a,a1,f,d,e,q],[7,b,c,a,a1,f,d,e,Q],[7,b,c,a,a1,f,d,e,18446744073659022588],[7,b,c,a,a1,f,d,e,b3],[7,b,c,a,a1,f,d,e,l],[7,b,c,a,a1,g,d,e],[7,b,c,a,18374403900871474942,f,d,e]]
def K_244 : List ℕ := [7,b,c,a,18374686479671623680,G,f,d,e]
def S_244 : List (List ℕ) := [[7,b,c,a,18374686479671623680,H,f,d,e],[7,b,c,a,18374686479671623680,f,b1,d,e],[7,b,c,a,18374686479671623680,f,d,e],[7,b,c,a,G,G,f,d,e],[7,b,c,a,G,H,f,d,e],[7,b,c,a,G,f,f,d,e],[7,b,c,a,G,f,18422724877122972330,d,e],[7,b,c,a,G,f,a8,d,e],[7,b,c,a,G,f,18432332555757604044,d,e],[7,b,c,a,G,f,a9,d,e],[7,b,c,a,G,f,f5,d,e],[7,b,c,a,G,f,g,d,e],[7,b,c,a,G,f,b1,d,e],[7,b,c,a,G,f,d,d,e],[7,b,c,a,G,f,d,p,e],[7,b,c,a,G,f,d,T,e],[7,b,c,a,G,f,d,R,e],[7,b,c,a,G,f,d,b2,e],[7,b,c,a,G,f,d,e],[7,b,c,a,G,f,d,e,e],[7,b,c,a,G,f,d,e,S],[7,b,c,a,G,f,d,e,q],[7,b,c,a,G,f,d,e,Q],[7,b,c,a,G,f,d,e,18446744073692774400],[7,b,c,a,G,f,d,e,b3],[7,b,c,a,G,f,d,e,l],[7,b,c,a,G,f,b2,e],[7,b,c,a,G,f,e,l],[7,b,c,a,G,g,d,e]]
def K_245 : List ℕ := [7,b,c,a,G,d,b2,e]
def S_245 : List (List ℕ) := [[7,b,c,a,M,f,d,p,e],[7,b,c,a,M,f,d,e],[7,b,c,a,M,d,p,e],[7,b,c,a,M,d,e],[7,b,c,a,18374910784321932288,f,d,T,e],[7,b,c,a,18374910784321932288,f,d,e],[7,b,c,a,18374950366740541440,f,d,R,e],[7,b,c,a,18374950366740541440,f,d,e],[7,b,c,a,H,H,f,d,e],[7,b,c,a,H,f,f,d,e],[7,b,c,a,H,f,18422818334185269930,d,e],[7,b,c,a,H,f,a8,d,e],[7,b,c,a,H,f,18432388629994982604,d,e],[7,b,c,a,H,f,a9,d,e],[7,b,c,a,H,f,f6,d,e],[7,b,c,a,H,f,g,d,e],[7,b,c,a,H,f,b1,d,e],[7,b,c,a,H,f,d,d,e],[7,b,c,a,H,f,d,p,e],[7,b,c,a,H,f,d,T,e],[7,b,c,a,H,f,d,R,e],[7,b,c,a,H,f,d,18446742978492825600,e],[7,b,c,a,H,f,d,b2,e],[7,b,c,a,H,f,d,e],[7,b,c,a,H,f,d,e,e],[7,b,c,a,H,f,d,e,S],[7,b,c,a,H,f,d,e,q]]
def K_246 : List ℕ := [7,b,c,a,H,f,d,e,Q]
def S_246 : List (List ℕ) := [[7,b,c,a,H,f,d,e,b3],[7,b,c,a,H,f,d,e,l],[7,b,c,a,H,f,d,b3],[7,b,c,a,H,f,d,l],[7,b,c,a,H,g,d,e],[7,b,c,a,H,d,e,b3],[7,b,c,a,18374966857988876800,f,d,e],[7,b,c,a,18374966857988876800,f,d,e,S],[7,b,c,a,N,f,d,e],[7,b,c,a,N,f,d,e,q],[7,b,c,a,N,d,e],[7,b,c,a,N,d,e,q],[7,b,c,a,18374966859163299840,f,d,e],[7,b,c,a,18374966859163299840,f,d,e,Q],[7,b,c,a,18374966859414896640,f,d,e],[7,b,c,a,18374966859414896640,f,d,e,l],[7,b,c,a,f,f,f,d,e],[7,b,c,a,f,f,a8,d,e],[7,b,c,a,f,f,a9,d,e],[7,b,c,a,f,f,g,d,e],[7,b,c,a,f,f,b1,d,e]]
def K_247 : List ℕ := [7,b,c,a,f,f,d,d,e]
def S_247 : List (List ℕ) := [[7,b,c,a,f,f,d,p,e],[7,b,c,a,f,f,d,T,e],[7,b,c,a,f,f,d,R,e],[7,b,c,a,f,f,d,b2,e],[7,b,c,a,f,f,d,e],[7,b,c,a,f,f,d,e,e],[7,b,c,a,f,f,d,e,S],[7,b,c,a,f,f,d,e,q],[7,b,c,a,f,f,d,e,Q],[7,b,c,a,f,f,d,e,b3],[7,b,c,a,f,f,d,e,l],[7,b,c,a,f,18374966859431673855,d,e],[7,b,c,a,f,18374967954631622655,d,e],[7,b,c,a,f,18379189048491114255,d,e],[7,b,c,a,f,18389322302273879859,d,e],[7,b,c,a,f,18398892597513158485,d,e],[7,b,c,a,f,18413248040372076424,d,e],[7,b,c,a,f,a6,d,e],[7,b,c,a,f,18422537230001766400,a8,d,e],[7,b,c,a,f,18422537230001766400,d,e],[7,b,c,a,f,18422724877122972330,d,e]]
def K_248 : List ℕ := [7,b,c,a,f,18422817605466914560,d,e]
def S_248 : List (List ℕ) := [[7,b,c,a,f,18422818331321958400,a8,d,e],[7,b,c,a,f,18422818331321958400,d,e],[7,b,c,a,f,18422818334185269930,d,e],[7,b,c,a,f,18422818335600213760,d,e],[7,b,c,a,f,a8,a8,d,e],[7,b,c,a,f,a8,a9,d,e],[7,b,c,a,f,a8,18441958926089912302,d,e],[7,b,c,a,f,a8,g,d,e],[7,b,c,a,f,a8,d0,d,e],[7,b,c,a,f,a8,b1,d,e],[7,b,c,a,f,a8,d,d,e],[7,b,c,a,f,a8,d,p,e],[7,b,c,a,f,a8,d,T,e],[7,b,c,a,f,a8,d,R,e],[7,b,c,a,f,a8,d,b2,e],[7,b,c,a,f,a8,d,18446743708637331370,e],[7,b,c,a,f,a8,d,e],[7,b,c,a,f,a8,d,e,e],[7,b,c,a,f,a8,d,e,S],[7,b,c,a,f,a8,d,e,q],[7,b,c,a,f,a8,d,e,Q],[7,b,c,a,f,a8,d,e,b3],[7,b,c,a,f,a8,d,e,18446744073703980970],[7,b,c,a,f,a8,d,e,l],[7,b,c,a,f,a7,d,e],[7,b,c,a,f,18432107379212156928,a9,d,e],[7,b,c,a,f,18432107379212156928,d,e]]
def K_249 : List ℕ := [7,b,c,a,f,18432332555757604044,d,e]
def S_249 : List (List ℕ) := [[7,b,c,a,f,18432387754677305088,d,e],[7,b,c,a,f,18432388626559008768,a9,d,e],[7,b,c,a,f,18432388626559008768,d,e],[7,b,c,a,f,18432388629994982604,d,e],[7,b,c,a,f,18432388630837264128,d,e],[7,b,c,a,f,a9,a9,d,e],[7,b,c,a,f,a9,18441958926089912302,d,e],[7,b,c,a,f,a9,g,d,e],[7,b,c,a,f,a9,d1,d,e],[7,b,c,a,f,a9,b1,d,e],[7,b,c,a,f,a9,d,d,e],[7,b,c,a,f,a9,d,p,e],[7,b,c,a,f,a9,d,T,e],[7,b,c,a,f,a9,d,R,e],[7,b,c,a,f,a9,d,b2,e],[7,b,c,a,f,a9,d,18446743854666219468,e],[7,b,c,a,f,a9,d,e],[7,b,c,a,f,a9,d,e,e],[7,b,c,a,f,a9,d,e,S],[7,b,c,a,f,a9,d,e,q],[7,b,c,a,f,a9,d,e,Q],[7,b,c,a,f,a9,d,e,b3],[7,b,c,a,f,a9,d,e,18446744073706209228],[7,b,c,a,f,a9,d,e,l],[7,b,c,a,f,18441958926089912302,d,e],[7,b,c,a,f,j,g,d,e],[7,b,c,a,f,j,g,e]]
def K_250 : List ℕ := [7,b,c,a,f,j,d,e]
def S_250 : List (List ℕ) := [[7,b,c,a,f,j,e],[7,b,c,a,f,f5,d,e],[7,b,c,a,f,a5,d,e],[7,b,c,a,f,k,g,d],[7,b,c,a,f,k,g,d,e],[7,b,c,a,f,k,d],[7,b,c,a,f,k,d,e],[7,b,c,a,f,f6,d,e],[7,b,c,a,f,a4,d,e],[7,b,c,a,f,g,g,d,e],[7,b,c,a,f,g,d0,d,e],[7,b,c,a,f,g,d1,d,e],[7,b,c,a,f,g,b1,d,e],[7,b,c,a,f,g,d,d,e],[7,b,c,a,f,g,d,p,e],[7,b,c,a,f,g,d,T,e],[7,b,c,a,f,g,d,R,e],[7,b,c,a,f,g,d,b2,e],[7,b,c,a,f,g,d,e2,e],[7,b,c,a,f,g,d,e],[7,b,c,a,f,g,d,e,e],[7,b,c,a,f,g,d,e,S],[7,b,c,a,f,g,d,e,q]]
def K_251 : List ℕ := [7,b,c,a,f,g,d,e,Q]
def S_251 : List (List ℕ) := [[7,b,c,a,f,g,d,e,b3],[7,b,c,a,f,g,d,e,e3],[7,b,c,a,f,g,d,e,l],[7,b,c,a,f,d0,d,e],[7,b,c,a,f,d1,d,e],[7,b,c,a,f,b1,b1,d,e],[7,b,c,a,f,b1,d,d,e],[7,b,c,a,f,b1,d,18446650248717314730,e],[7,b,c,a,f,b1,d,p,e],[7,b,c,a,f,b1,d,18446687778714209484,e],[7,b,c,a,f,b1,d,T,e],[7,b,c,a,f,b1,d,18446727516357980400,e],[7,b,c,a,f,b1,d,R,e],[7,b,c,a,f,b1,d,18446742978476179200,e],[7,b,c,a,f,b1,d,b2,e],[7,b,c,a,f,b1,d,e],[7,b,c,a,f,b1,d,e,e],[7,b,c,a,f,b1,d,e,S],[7,b,c,a,f,b1,d,e,q],[7,b,c,a,f,b1,d,e,Q],[7,b,c,a,f,b1,d,e,b3],[7,b,c,a,f,b1,d,e,l],[7,b,c,a,f,b1,d,l],[7,b,c,a,f,b1,e,l],[7,b,c,a,f,18446462601596108800,d,e],[7,b,c,a,f,18446462601596108800,d,e,S],[7,b,c,a,f,i1,d,e]]
def K_252 : List ℕ := [7,b,c,a,f,i1,d,e,q]
def S_252 : List (List ℕ) := [[7,b,c,a,f,18446462602775101440,d,e],[7,b,c,a,f,18446462602775101440,d,e,Q],[7,b,c,a,f,18446462603011031040,d,e],[7,b,c,a,f,18446462603011031040,d,e,b3],[7,b,c,a,f,d,d,d,e],[7,b,c,a,f,d,d,p,e],[7,b,c,a,f,d,d,T,e],[7,b,c,a,f,d,d,R,e],[7,b,c,a,f,d,d,b2,e],[7,b,c,a,f,d,d,e],[7,b,c,a,f,d,d,e,e],[7,b,c,a,f,d,d,e,S],[7,b,c,a,f,d,d,e,q],[7,b,c,a,f,d,d,e,Q],[7,b,c,a,f,d,d,e,b3],[7,b,c,a,f,d,d,e,l],[7,b,c,a,f,d,18446462603027808255,e],[7,b,c,a,f,d,18446463698244403455,e],[7,b,c,a,f,d,18446479160126672655,e],[7,b,c,a,f,d,18446518897164104499,e],[7,b,c,a,f,d,18446556426588345685,e],[7,b,c,a,f,d,Z,e],[7,b,c,a,f,d,18446639212082995360,e]]
def K_253 : List ℕ := [7,b,c,a,f,d,18446649520004508160,e]
def S_253 : List (List ℕ) := [[7,b,c,a,f,d,i3,p,e],[7,b,c,a,f,d,i3,e],[7,b,c,a,f,d,18446650248717314730,e],[7,b,c,a,f,d,V,e],[7,b,c,a,f,d,p,p,e],[7,b,c,a,f,d,p,T,e],[7,b,c,a,f,d,p,18446725308997431022,e],[7,b,c,a,f,d,p,R,e],[7,b,c,a,f,d,p,18446738554676574970,e],[7,b,c,a,f,d,p,b2,e],[7,b,c,a,f,d,p,18446743708637331370,e],[7,b,c,a,f,d,p,e],[7,b,c,a,f,d,p,e,e],[7,b,c,a,f,d,p,e,S],[7,b,c,a,f,d,p,e,q],[7,b,c,a,f,d,p,e,Q],[7,b,c,a,f,d,p,e,b3],[7,b,c,a,f,d,p,e,l],[7,b,c,a,f,d,p,e,18446744073709529770],[7,b,c,a,f,d,18446674533894045888,e],[7,b,c,a,f,d,18446686903399861248,e],[7,b,c,a,f,d,18446687775278235648,T,e],[7,b,c,a,f,d,18446687775278235648,e],[7,b,c,a,f,d,18446687778714209484,e]]
def K_254 : List ℕ := [7,b,c,a,f,d,18446687779573137408,e]
def S_254 : List (List ℕ) := [[7,b,c,a,f,d,T,T,e],[7,b,c,a,f,d,T,18446725308997431022,e],[7,b,c,a,f,d,T,R,e],[7,b,c,a,f,d,T,18446740762289765628,e],[7,b,c,a,f,d,T,b2,e],[7,b,c,a,f,d,T,18446743854666219468,e],[7,b,c,a,f,d,T,e],[7,b,c,a,f,d,T,e,e],[7,b,c,a,f,d,T,e,S],[7,b,c,a,f,d,T,e,q],[7,b,c,a,f,d,T,e,Q],[7,b,c,a,f,d,T,e,b3],[7,b,c,a,f,d,T,e,l],[7,b,c,a,f,d,T,e,18446744073709538508],[7,b,c,a,f,d,18446725308997431022,e],[7,b,c,a,f,d,18446726485818470400,e],[7,b,c,a,f,d,18446727512315658240,R,e],[7,b,c,a,f,d,18446727512315658240,e],[7,b,c,a,f,d,18446727516357980400,e],[7,b,c,a,f,d,x,e],[7,b,c,a,f,d,R,R,e],[7,b,c,a,f,d,R,18446738554676574970,e],[7,b,c,a,f,d,R,18446740762289765628,e],[7,b,c,a,f,d,R,b2,e],[7,b,c,a,f,d,R,e2,e],[7,b,c,a,f,d,R,e]]
def K_255 : List ℕ := [7,b,c,a,f,d,R,e,e]
def S_255 : List (List ℕ) := [[7,b,c,a,f,d,R,e,S],[7,b,c,a,f,d,R,e,q],[7,b,c,a,f,d,R,e,Q],[7,b,c,a,f,d,R,e,b3],[7,b,c,a,f,d,R,e,l],[7,b,c,a,f,d,R,e,18446744073709547760],[7,b,c,a,f,d,18446738554676574970,e],[7,b,c,a,f,d,18446740762289765628,e],[7,b,c,a,f,d,18446742974197923840,b2,e],[7,b,c,a,f,d,18446742974197923840,e],[7,b,c,a,f,d,18446742978476179200,e],[7,b,c,a,f,d,18446742978492825600,e],[7,b,c,a,f,d,b2,b2,e],[7,b,c,a,f,d,b2,18446743708637331370,e],[7,b,c,a,f,d,b2,18446743854666219468,e],[7,b,c,a,f,d,b2,e2,e],[7,b,c,a,f,d,b2,e],[7,b,c,a,f,d,b2,e,e],[7,b,c,a,f,d,b2,e,S],[7,b,c,a,f,d,b2,e,q],[7,b,c,a,f,d,b2,e,Q],[7,b,c,a,f,d,b2,e,b3],[7,b,c,a,f,d,b2,e,l],[7,b,c,a,f,d,b2,e,18446744073709551360],[7,b,c,a,f,d,18446743708637331370,e],[7,b,c,a,f,d,18446743854666219468,e]]
def K_256 : List ℕ := [7,b,c,a,f,d,e2,e]
def S_256 : List (List ℕ) := [[7,b,c,a,f,d,e],[7,b,c,a,f,d,e,e],[7,b,c,a,f,d,e,e,e],[7,b,c,a,f,d,e,e,S],[7,b,c,a,f,d,e,e,q],[7,b,c,a,f,d,e,e,Q],[7,b,c,a,f,d,e,e,b3],[7,b,c,a,f,d,e,e,l],[7,b,c,a,f,d,e,18446744069414649855],[7,b,c,a,f,d,e,18446744069431296255],[7,b,c,a,f,d,e,18446744069667229455],[7,b,c,a,f,d,e,18446744070273577779],[7,b,c,a,f,d,e,18446744070846240085],[7,b,c,a,f,d,e,Y],[7,b,c,a,f,d,e,18446744072109465760],[7,b,c,a,f,d,e,18446744072266754560],[7,b,c,a,f,d,e,18446744072277852160],[7,b,c,a,f,d,e,S]]
def K_257 : List ℕ := [7,b,c,a,f,d,e,S,S]
def S_257 : List (List ℕ) := [[7,b,c,a,f,d,e,S,q],[7,b,c,a,f,d,e,S,18446744073423220462],[7,b,c,a,f,d,e,S,Q],[7,b,c,a,f,d,e,S,18446744073625336570],[7,b,c,a,f,d,e,S,b3],[7,b,c,a,f,d,e,S,18446744073703980970],[7,b,c,a,f,d,e,S,l],[7,b,c,a,f,d,e,S,18446744073709529770],[7,b,c,a,f,d,e,18446744072648442048],[7,b,c,a,f,d,e,18446744072837188608],[7,b,c,a,f,d,e,U],[7,b,c,a,f,d,e,q],[7,b,c,a,f,d,e,q,q],[7,b,c,a,f,d,e,q,18446744073423220462],[7,b,c,a,f,d,e,q,Q],[7,b,c,a,f,d,e,q,18446744073659022588],[7,b,c,a,f,d,e,q,b3],[7,b,c,a,f,d,e,q,18446744073706209228],[7,b,c,a,f,d,e,q,l],[7,b,c,a,f,d,e,q,18446744073709538508],[7,b,c,a,f,d,e,18446744073423220462],[7,b,c,a,f,d,e,18446744073441177600],[7,b,c,a,f,d,e,y],[7,b,c,a,f,d,e,Q]]
def K_258 : List ℕ := [7,b,c,a,f,d,e,Q,Q]
def S_258 : List (List ℕ) := [[7,b,c,a,f,d,e,Q,18446744073625336570],[7,b,c,a,f,d,e,Q,18446744073659022588],[7,b,c,a,f,d,e,Q,b3],[7,b,c,a,f,d,e,Q,e3],[7,b,c,a,f,d,e,Q,l],[7,b,c,a,f,d,e,Q,18446744073709547760],[7,b,c,a,f,d,e,18446744073625336570],[7,b,c,a,f,d,e,18446744073659022588],[7,b,c,a,f,d,e,18446744073692774400],[7,b,c,a,f,d,e,b3],[7,b,c,a,f,d,e,b3,b3],[7,b,c,a,f,d,e,b3,18446744073703980970],[7,b,c,a,f,d,e,b3,18446744073706209228],[7,b,c,a,f,d,e,b3,e3],[7,b,c,a,f,d,e,b3,l],[7,b,c,a,f,d,e,b3,18446744073709551360],[7,b,c,a,f,d,e,18446744073703980970],[7,b,c,a,f,d,e,18446744073706209228],[7,b,c,a,f,d,e,e3],[7,b,c,a,f,d,e,l],[7,b,c,a,f,d,e,l,l],[7,b,c,a,f,d,e,l,18446744073709529770],[7,b,c,a,f,d,e,l,18446744073709538508],[7,b,c,a,f,d,e,l,18446744073709547760]]
def K_259 : List ℕ := [7,b,c,a,f,d,e,l,18446744073709551360]
def S_259 : List (List ℕ) := [[7,b,c,a,f,d,e,18446744073709529770],[7,b,c,a,f,d,e,18446744073709538508],[7,b,c,a,f,d,e,18446744073709547760],[7,b,c,a,f,d,e,18446744073709551360],[7,b,c,a,f,d,e,18446744073709551615],[7,b,c,a,f,d,Y],[7,b,c,a,f,d,S,q],[7,b,c,a,f,d,U],[7,b,c,a,f,d,q,l],[7,b,c,a,f,d,y],[7,b,c,a,f,d,Q,l],[7,b,c,a,f,Z,e],[7,b,c,a,f,V,e],[7,b,c,a,f,p,T,e],[7,b,c,a,f,p,e,l]]
def K_260 : List ℕ := [7,b,c,a,f,x,e]
def S_260 : List (List ℕ) := [[7,b,c,a,f,R,e,l],[7,b,c,a,a6,d,e],[7,b,c,a,a8,g,d,e],[7,b,c,a,a7,d,e],[7,b,c,a,a9,g,d,e],[7,b,c,a,j,g,d,e],[7,b,c,a,j,g,e],[7,b,c,a,a5,d,e],[7,b,c,a,k,g,d],[7,b,c,a,k,g,d,e],[7,b,c,a,a4,d,e],[7,b,c,a,g,g,d,e],[7,b,c,a,g,d0,d,e],[7,b,c,a,g,d1,d,e],[7,b,c,a,g,b1,d,e]]
def K_261 : List ℕ := [7,b,c,a,g,d,d,e]
def S_261 : List (List ℕ) := [[7,b,c,a,g,d,p,e],[7,b,c,a,g,d,T,e],[7,b,c,a,g,d,R,e],[7,b,c,a,g,d,b2,e],[7,b,c,a,g,d,e2,e],[7,b,c,a,g,d,e],[7,b,c,a,g,d,e,e],[7,b,c,a,g,d,e,S],[7,b,c,a,g,d,e,q],[7,b,c,a,g,d,e,Q],[7,b,c,a,g,d,e,b3],[7,b,c,a,g,d,e,e3],[7,b,c,a,g,d,e,l],[7,b,n,a,f,d,e],[7,b,w,a,f,d,e,q]]
def K_262 : List ℕ := [7,A,c,o,a,f,d,e]
def S_262 : List (List ℕ) := [[7,c,o,a,f,d,e],[7,c,w,a,f,d,p,e],[8,t,b,c,a,f,d],[8,t,b,c,a,f,d,e],[8,u,b,c,a,f,d,e],[8,u,b,c,a,f,e],[8,v,b,c,a,f,d,e],[8,v,b,c,a,d,e],[8,m,b,c,a,f,d,e],[8,m,b,c,f,d,e],[8,r,b,c,a,f,d,e],[8,r,b,a,f,d,e],[8,s,b,c,a,f,d,e]]
def K_263 : List ℕ := [8,s,c,a,f,d,e]
def S_263 : List (List ℕ) := [[8,a3,b,c,a,f,d,e],[8,K,b,c,a,f,d,e],[8,I,b,c,a,f,d,e],[8,O,b,c,a,f,d,e],[8,z,b,c,a,f,d,e],[8,b,b,c,a,f,d,e],[8,b,L,c,a,f,d,e],[8,b,J,c,a,f,d,e],[8,b,A,c,a,f,d,e],[8,b,P,c,a,f,d,e],[8,b,c,c,a,f,d,e]]
def K_264 : List ℕ := [8,b,c,w,a,f,d,e]
def S_264 : List (List ℕ) := [[8,b,c,b4,a,f,d,e],[8,b,c,C,a,f,d,e],[8,b,c,B,a,f,d,e],[8,b,c,a,a,f,d,e],[8,b,c,a,a0,f,d,e],[8,b,c,a,a1,f,d,e],[8,b,c,a,G,f,d,e],[8,b,c,a,H,f,d,e],[8,b,c,a,f,f,d,e],[8,b,c,a,f,a8,d,e],[8,b,c,a,f,a9,d,e]]
def K_265 : List ℕ := [8,b,c,a,f,g,d,e]
def S_265 : List (List ℕ) := [[8,b,c,a,f,b1,d,e],[8,b,c,a,f,d,d,e],[8,b,c,a,f,d,p,e],[8,b,c,a,f,d,T,e],[8,b,c,a,f,d,R,e],[8,b,c,a,f,d,b2,e],[8,b,c,a,f,d,e],[8,b,c,a,f,d,e,e],[8,b,c,a,f,d,e,S],[8,b,c,a,f,d,e,q],[8,b,c,a,f,d,e,Q]]
def K_266 : List ℕ := [8,b,c,a,f,d,e,b3]
def S_266 : List (List ℕ) := [[8,b,c,a,f,d,e,l],[8,b,c,a,g,d,e],[9,b,c,a,f,d,e]]
def T_cert : BT := (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_0) K_1 (ofB 12 S_1)) K_2 (BT.nd (ofB 12 S_2) K_3 (ofB 12 S_3))) K_4 (BT.nd (BT.nd (ofB 12 S_4) K_5 (ofB 12 S_5)) K_6 (BT.nd (ofB 12 S_6) K_7 (ofB 12 S_7)))) K_8 (BT.nd (BT.nd (BT.nd (ofB 12 S_8) K_9 (ofB 12 S_9)) K_10 (BT.nd (ofB 12 S_10) K_11 (ofB 12 S_11))) K_12 (BT.nd (BT.nd (ofB 12 S_12) K_13 (ofB 12 S_13)) K_14 (BT.nd (ofB 12 S_14) K_15 (ofB 12 S_15))))) K_16 (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_16) K_17 (ofB 12 S_17)) K_18 (BT.nd (ofB 12 S_18) K_19 (ofB 12 S_19))) K_20 (BT.nd (BT.nd (ofB 12 S_20) K_21 (ofB 12 S_21)) K_22 (BT.nd (ofB 12 S_22) K_23 (ofB 12 S_23)))) K_24 (BT.nd (BT.nd (BT.nd (ofB 12 S_24) K_25 (ofB 12 S_25)) K_26 (BT.nd (ofB 12 S_26) K_27 (ofB 12 S_27))) K_28 (BT.nd (BT.nd (ofB 12 S_28) K_29 (ofB 12 S_29)) K_30 (BT.nd (ofB 12 S_30) K_31 (BT.nd (ofB 12 S_31) K_32 (ofB 12 S_32))))))) K_33 (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_33) K_34 (ofB 12 S_34)) K_35 (BT.nd (ofB 12 S_35) K_36 (ofB 12 S_36))) K_37 (BT.nd (BT.nd (ofB 12 S_37) K_38 (ofB 12 S_38)) K_39 (BT.nd (ofB 12 S_39) K_40 (ofB 12 S_40)))) K_41 (BT.nd (BT.nd (BT.nd (ofB 12 S_41) K_42 (ofB 12 S_42)) K_43 (BT.nd (ofB 12 S_43) K_44 (ofB 12 S_44))) K_45 (BT.nd (BT.nd (ofB 12 S_45) K_46 (ofB 12 S_46)) K_47 (BT.nd (ofB 12 S_47) K_48 (ofB 12 S_48))))) K_49 (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_49) K_50 (ofB 12 S_50)) K_51 (BT.nd (ofB 12 S_51) K_52 (ofB 12 S_52))) K_53 (BT.nd (BT.nd (ofB 12 S_53) K_54 (ofB 12 S_54)) K_55 (BT.nd (ofB 12 S_55) K_56 (ofB 12 S_56)))) K_57 (BT.nd (BT.nd (BT.nd (ofB 12 S_57) K_58 (ofB 12 S_58)) K_59 (BT.nd (ofB 12 S_59) K_60 (ofB 12 S_60))) K_61 (BT.nd (BT.nd (ofB 12 S_61) K_62 (ofB 12 S_62)) K_63 (BT.nd (ofB 12 S_63) K_64 (BT.nd (ofB 12 S_64) K_65 (ofB 12 S_65)))))))) K_66 (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_66) K_67 (ofB 12 S_67)) K_68 (BT.nd (ofB 12 S_68) K_69 (ofB 12 S_69))) K_70 (BT.nd (BT.nd (ofB 12 S_70) K_71 (ofB 12 S_71)) K_72 (BT.nd (ofB 12 S_72) K_73 (ofB 12 S_73)))) K_74 (BT.nd (BT.nd (BT.nd (ofB 12 S_74) K_75 (ofB 12 S_75)) K_76 (BT.nd (ofB 12 S_76) K_77 (ofB 12 S_77))) K_78 (BT.nd (BT.nd (ofB 12 S_78) K_79 (ofB 12 S_79)) K_80 (BT.nd (ofB 12 S_80) K_81 (ofB 12 S_81))))) K_82 (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_82) K_83 (ofB 12 S_83)) K_84 (BT.nd (ofB 12 S_84) K_85 (ofB 12 S_85))) K_86 (BT.nd (BT.nd (ofB 12 S_86) K_87 (ofB 12 S_87)) K_88 (BT.nd (ofB 12 S_88) K_89 (ofB 12 S_89)))) K_90 (BT.nd (BT.nd (BT.nd (ofB 12 S_90) K_91 (ofB 12 S_91)) K_92 (BT.nd (ofB 12 S_92) K_93 (ofB 12 S_93))) K_94 (BT.nd (BT.nd (ofB 12 S_94) K_95 (ofB 12 S_95)) K_96 (BT.nd (ofB 12 S_96) K_97 (BT.nd (ofB 12 S_97) K_98 (ofB 12 S_98))))))) K_99 (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_99) K_100 (ofB 12 S_100)) K_101 (BT.nd (ofB 12 S_101) K_102 (ofB 12 S_102))) K_103 (BT.nd (BT.nd (ofB 12 S_103) K_104 (ofB 12 S_104)) K_105 (BT.nd (ofB 12 S_105) K_106 (ofB 12 S_106)))) K_107 (BT.nd (BT.nd (BT.nd (ofB 12 S_107) K_108 (ofB 12 S_108)) K_109 (BT.nd (ofB 12 S_109) K_110 (ofB 12 S_110))) K_111 (BT.nd (BT.nd (ofB 12 S_111) K_112 (ofB 12 S_112)) K_113 (BT.nd (ofB 12 S_113) K_114 (BT.nd (ofB 12 S_114) K_115 (ofB 12 S_115)))))) K_116 (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_116) K_117 (ofB 12 S_117)) K_118 (BT.nd (ofB 12 S_118) K_119 (ofB 12 S_119))) K_120 (BT.nd (BT.nd (ofB 12 S_120) K_121 (ofB 12 S_121)) K_122 (BT.nd (ofB 12 S_122) K_123 (ofB 12 S_123)))) K_124 (BT.nd (BT.nd (BT.nd (ofB 12 S_124) K_125 (ofB 12 S_125)) K_126 (BT.nd (ofB 12 S_126) K_127 (ofB 12 S_127))) K_128 (BT.nd (BT.nd (ofB 12 S_128) K_129 (ofB 12 S_129)) K_130 (BT.nd (ofB 12 S_130) K_131 (BT.nd (ofB 12 S_131) K_132 (ofB 12 S_132))))))))) K_133 (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_133) K_134 (ofB 12 S_134)) K_135 (BT.nd (ofB 12 S_135) K_136 (ofB 12 S_136))) K_137 (BT.nd (BT.nd (ofB 12 S_137) K_138 (ofB 12 S_138)) K_139 (BT.nd (ofB 12 S_139) K_140 (ofB 12 S_140)))) K_141 (BT.nd (BT.nd (BT.nd (ofB 12 S_141) K_142 (ofB 12 S_142)) K_143 (BT.nd (ofB 12 S_143) K_144 (ofB 12 S_144))) K_145 (BT.nd (BT.nd (ofB 12 S_145) K_146 (ofB 12 S_146)) K_147 (BT.nd (ofB 12 S_147) K_148 (ofB 12 S_148))))) K_149 (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_149) K_150 (ofB 12 S_150)) K_151 (BT.nd (ofB 12 S_151) K_152 (ofB 12 S_152))) K_153 (BT.nd (BT.nd (ofB 12 S_153) K_154 (ofB 12 S_154)) K_155 (BT.nd (ofB 12 S_155) K_156 (ofB 12 S_156)))) K_157 (BT.nd (BT.nd (BT.nd (ofB 12 S_157) K_158 (ofB 12 S_158)) K_159 (BT.nd (ofB 12 S_159) K_160 (ofB 12 S_160))) K_161 (BT.nd (BT.nd (ofB 12 S_161) K_162 (ofB 12 S_162)) K_163 (BT.nd (ofB 12 S_163) K_164 (BT.nd (ofB 12 S_164) K_165 (ofB 12 S_165))))))) K_166 (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_166) K_167 (ofB 12 S_167)) K_168 (BT.nd (ofB 12 S_168) K_169 (ofB 12 S_169))) K_170 (BT.nd (BT.nd (ofB 12 S_170) K_171 (ofB 12 S_171)) K_172 (BT.nd (ofB 12 S_172) K_173 (ofB 12 S_173)))) K_174 (BT.nd (BT.nd (BT.nd (ofB 12 S_174) K_175 (ofB 12 S_175)) K_176 (BT.nd (ofB 12 S_176) K_177 (ofB 12 S_177))) K_178 (BT.nd (BT.nd (ofB 12 S_178) K_179 (ofB 12 S_179)) K_180 (BT.nd (ofB 12 S_180) K_181 (BT.nd (ofB 12 S_181) K_182 (ofB 12 S_182)))))) K_183 (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_183) K_184 (ofB 12 S_184)) K_185 (BT.nd (ofB 12 S_185) K_186 (ofB 12 S_186))) K_187 (BT.nd (BT.nd (ofB 12 S_187) K_188 (ofB 12 S_188)) K_189 (BT.nd (ofB 12 S_189) K_190 (ofB 12 S_190)))) K_191 (BT.nd (BT.nd (BT.nd (ofB 12 S_191) K_192 (ofB 12 S_192)) K_193 (BT.nd (ofB 12 S_193) K_194 (ofB 12 S_194))) K_195 (BT.nd (BT.nd (ofB 12 S_195) K_196 (ofB 12 S_196)) K_197 (BT.nd (ofB 12 S_197) K_198 (BT.nd (ofB 12 S_198) K_199 (ofB 12 S_199)))))))) K_200 (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_200) K_201 (ofB 12 S_201)) K_202 (BT.nd (ofB 12 S_202) K_203 (ofB 12 S_203))) K_204 (BT.nd (BT.nd (ofB 12 S_204) K_205 (ofB 12 S_205)) K_206 (BT.nd (ofB 12 S_206) K_207 (ofB 12 S_207)))) K_208 (BT.nd (BT.nd (BT.nd (ofB 12 S_208) K_209 (ofB 12 S_209)) K_210 (BT.nd (ofB 12 S_210) K_211 (ofB 12 S_211))) K_212 (BT.nd (BT.nd (ofB 12 S_212) K_213 (ofB 12 S_213)) K_214 (BT.nd (ofB 12 S_214) K_215 (ofB 12 S_215))))) K_216 (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_216) K_217 (ofB 12 S_217)) K_218 (BT.nd (ofB 12 S_218) K_219 (ofB 12 S_219))) K_220 (BT.nd (BT.nd (ofB 12 S_220) K_221 (ofB 12 S_221)) K_222 (BT.nd (ofB 12 S_222) K_223 (ofB 12 S_223)))) K_224 (BT.nd (BT.nd (BT.nd (ofB 12 S_224) K_225 (ofB 12 S_225)) K_226 (BT.nd (ofB 12 S_226) K_227 (ofB 12 S_227))) K_228 (BT.nd (BT.nd (ofB 12 S_228) K_229 (ofB 12 S_229)) K_230 (BT.nd (ofB 12 S_230) K_231 (BT.nd (ofB 12 S_231) K_232 (ofB 12 S_232))))))) K_233 (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_233) K_234 (ofB 12 S_234)) K_235 (BT.nd (ofB 12 S_235) K_236 (ofB 12 S_236))) K_237 (BT.nd (BT.nd (ofB 12 S_237) K_238 (ofB 12 S_238)) K_239 (BT.nd (ofB 12 S_239) K_240 (ofB 12 S_240)))) K_241 (BT.nd (BT.nd (BT.nd (ofB 12 S_241) K_242 (ofB 12 S_242)) K_243 (BT.nd (ofB 12 S_243) K_244 (ofB 12 S_244))) K_245 (BT.nd (BT.nd (ofB 12 S_245) K_246 (ofB 12 S_246)) K_247 (BT.nd (ofB 12 S_247) K_248 (BT.nd (ofB 12 S_248) K_249 (ofB 12 S_249)))))) K_250 (BT.nd (BT.nd (BT.nd (BT.nd (ofB 12 S_250) K_251 (ofB 12 S_251)) K_252 (BT.nd (ofB 12 S_252) K_253 (ofB 12 S_253))) K_254 (BT.nd (BT.nd (ofB 12 S_254) K_255 (ofB 12 S_255)) K_256 (BT.nd (ofB 12 S_256) K_257 (ofB 12 S_257)))) K_258 (BT.nd (BT.nd (BT.nd (ofB 12 S_258) K_259 (ofB 12 S_259)) K_260 (BT.nd (ofB 12 S_260) K_261 (ofB 12 S_261))) K_262 (BT.nd (BT.nd (ofB 12 S_262) K_263 (ofB 12 S_263)) K_264 (BT.nd (ofB 12 S_264) K_265 (BT.nd (ofB 12 S_265) K_266 (ofB 12 S_266))))))))))
def P_ : List ℕ → List (ℕ × ℕ) → Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert
abbrev A_ (l : List (List ℕ)) : Bool := l.all (fun x => P_ x [])
theorem c_0 : A_ (S_0) = true := by decide +kernel
theorem c_1 : A_ (K_1 :: S_1) = true := by decide +kernel
theorem c_2 : A_ (K_2 :: S_2) = true := by decide +kernel
theorem c_3 : A_ (K_3 :: S_3) = true := by decide +kernel
theorem c_4 : A_ (K_4 :: S_4) = true := by decide +kernel
theorem c_5 : A_ (K_5 :: S_5) = true := by decide +kernel
theorem c_6 : A_ (K_6 :: S_6) = true := by decide +kernel
theorem c_7 : A_ (K_7 :: S_7) = true := by decide +kernel
theorem c_8 : A_ (K_8 :: S_8) = true := by decide +kernel
theorem c_9 : A_ (K_9 :: S_9) = true := by decide +kernel
theorem c_10 : A_ (K_10 :: S_10) = true := by decide +kernel
theorem c_11 : A_ (K_11 :: S_11) = true := by decide +kernel
theorem c_12 : A_ (K_12 :: S_12) = true := by decide +kernel
theorem c_13 : A_ (K_13 :: S_13) = true := by decide +kernel
theorem c_14 : A_ (K_14 :: S_14) = true := by decide +kernel
theorem c_15 : A_ (K_15 :: S_15) = true := by decide +kernel
theorem c_16 : A_ (K_16 :: S_16) = true := by decide +kernel
theorem c_17 : A_ (K_17 :: S_17) = true := by decide +kernel
theorem c_18 : A_ (K_18 :: S_18) = true := by decide +kernel
theorem c_19 : A_ (K_19 :: S_19) = true := by decide +kernel
theorem c_20 : A_ (K_20 :: S_20) = true := by decide +kernel
theorem c_21 : A_ (K_21 :: S_21) = true := by decide +kernel
theorem c_22 : A_ (K_22 :: S_22) = true := by decide +kernel
theorem c_23 : A_ (K_23 :: S_23) = true := by decide +kernel
theorem c_24 : A_ (K_24 :: S_24) = true := by decide +kernel
theorem c_25 : A_ (K_25 :: S_25) = true := by decide +kernel
theorem c_26 : A_ (K_26 :: S_26) = true := by decide +kernel
theorem c_27 : A_ (K_27 :: S_27) = true := by decide +kernel
theorem c_28 : A_ (K_28 :: S_28) = true := by decide +kernel
theorem c_29 : A_ (K_29 :: S_29) = true := by decide +kernel
theorem c_30 : A_ (K_30 :: S_30) = true := by decide +kernel
theorem c_31 : A_ (K_31 :: S_31) = true := by decide +kernel
theorem c_32 : A_ (K_32 :: S_32) = true := by decide +kernel
theorem c_33 : A_ (K_33 :: S_33) = true := by decide +kernel
theorem c_34 : A_ (K_34 :: S_34) = true := by decide +kernel
theorem c_35 : A_ (K_35 :: S_35) = true := by decide +kernel
theorem c_36 : A_ (K_36 :: S_36) = true := by decide +kernel
theorem c_37 : A_ (K_37 :: S_37) = true := by decide +kernel
theorem c_38 : A_ (K_38 :: S_38) = true := by decide +kernel
theorem c_39 : A_ (K_39 :: S_39) = true := by decide +kernel
theorem c_40 : A_ (K_40 :: S_40) = true := by decide +kernel
theorem c_41 : A_ (K_41 :: S_41) = true := by decide +kernel
theorem c_42 : A_ (K_42 :: S_42) = true := by decide +kernel
theorem c_43 : A_ (K_43 :: S_43) = true := by decide +kernel
theorem c_44 : A_ (K_44 :: S_44) = true := by decide +kernel
theorem c_45 : A_ (K_45 :: S_45) = true := by decide +kernel
theorem c_46 : A_ (K_46 :: S_46) = true := by decide +kernel
theorem c_47 : A_ (K_47 :: S_47) = true := by decide +kernel
theorem c_48 : A_ (K_48 :: S_48) = true := by decide +kernel
theorem c_49 : A_ (K_49 :: S_49) = true := by decide +kernel
theorem c_50 : A_ (K_50 :: S_50) = true := by decide +kernel
theorem c_51 : A_ (K_51 :: S_51) = true := by decide +kernel
theorem c_52 : A_ (K_52 :: S_52) = true := by decide +kernel
theorem c_53 : A_ (K_53 :: S_53) = true := by decide +kernel
theorem c_54 : A_ (K_54 :: S_54) = true := by decide +kernel
theorem c_55 : A_ (K_55 :: S_55) = true := by decide +kernel
theorem c_56 : A_ (K_56 :: S_56) = true := by decide +kernel
theorem c_57 : A_ (K_57 :: S_57) = true := by decide +kernel
theorem c_58 : A_ (K_58 :: S_58) = true := by decide +kernel
theorem c_59 : A_ (K_59 :: S_59) = true := by decide +kernel
theorem c_60 : A_ (K_60 :: S_60) = true := by decide +kernel
theorem c_61 : A_ (K_61 :: S_61) = true := by decide +kernel
theorem c_62 : A_ (K_62 :: S_62) = true := by decide +kernel
theorem c_63 : A_ (K_63 :: S_63) = true := by decide +kernel
theorem c_64 : A_ (K_64 :: S_64) = true := by decide +kernel
theorem c_65 : A_ (K_65 :: S_65) = true := by decide +kernel
theorem c_66 : A_ (K_66 :: S_66) = true := by decide +kernel
theorem c_67 : A_ (K_67 :: S_67) = true := by decide +kernel
theorem c_68 : A_ (K_68 :: S_68) = true := by decide +kernel
theorem c_69 : A_ (K_69 :: S_69) = true := by decide +kernel
theorem c_70 : A_ (K_70 :: S_70) = true := by decide +kernel
theorem c_71 : A_ (K_71 :: S_71) = true := by decide +kernel
theorem c_72 : A_ (K_72 :: S_72) = true := by decide +kernel
theorem c_73 : A_ (K_73 :: S_73) = true := by decide +kernel
theorem c_74 : A_ (K_74 :: S_74) = true := by decide +kernel
theorem c_75 : A_ (K_75 :: S_75) = true := by decide +kernel
theorem c_76 : A_ (K_76 :: S_76) = true := by decide +kernel
theorem c_77 : A_ (K_77 :: S_77) = true := by decide +kernel
theorem c_78 : A_ (K_78 :: S_78) = true := by decide +kernel
theorem c_79 : A_ (K_79 :: S_79) = true := by decide +kernel
theorem c_80 : A_ (K_80 :: S_80) = true := by decide +kernel
theorem c_81 : A_ (K_81 :: S_81) = true := by decide +kernel
theorem c_82 : A_ (K_82 :: S_82) = true := by decide +kernel
theorem c_83 : A_ (K_83 :: S_83) = true := by decide +kernel
theorem c_84 : A_ (K_84 :: S_84) = true := by decide +kernel
theorem c_85 : A_ (K_85 :: S_85) = true := by decide +kernel
theorem c_86 : A_ (K_86 :: S_86) = true := by decide +kernel
theorem c_87 : A_ (K_87 :: S_87) = true := by decide +kernel
theorem c_88 : A_ (K_88 :: S_88) = true := by decide +kernel
theorem c_89 : A_ (K_89 :: S_89) = true := by decide +kernel
theorem c_90 : A_ (K_90 :: S_90) = true := by decide +kernel
theorem c_91 : A_ (K_91 :: S_91) = true := by decide +kernel
theorem c_92 : A_ (K_92 :: S_92) = true := by decide +kernel
theorem c_93 : A_ (K_93 :: S_93) = true := by decide +kernel
theorem c_94 : A_ (K_94 :: S_94) = true := by decide +kernel
theorem c_95 : A_ (K_95 :: S_95) = true := by decide +kernel
theorem c_96 : A_ (K_96 :: S_96) = true := by decide +kernel
theorem c_97 : A_ (K_97 :: S_97) = true := by decide +kernel
theorem c_98 : A_ (K_98 :: S_98) = true := by decide +kernel
theorem c_99 : A_ (K_99 :: S_99) = true := by decide +kernel
theorem c_100 : A_ (K_100 :: S_100) = true := by decide +kernel
theorem c_101 : A_ (K_101 :: S_101) = true := by decide +kernel
theorem c_102 : A_ (K_102 :: S_102) = true := by decide +kernel
theorem c_103 : A_ (K_103 :: S_103) = true := by decide +kernel
theorem c_104 : A_ (K_104 :: S_104) = true := by decide +kernel
theorem c_105 : A_ (K_105 :: S_105) = true := by decide +kernel
theorem c_106 : A_ (K_106 :: S_106) = true := by decide +kernel
theorem c_107 : A_ (K_107 :: S_107) = true := by decide +kernel
theorem c_108 : A_ (K_108 :: S_108) = true := by decide +kernel
theorem c_109 : A_ (K_109 :: S_109) = true := by decide +kernel
theorem c_110 : A_ (K_110 :: S_110) = true := by decide +kernel
theorem c_111 : A_ (K_111 :: S_111) = true := by decide +kernel
theorem c_112 : A_ (K_112 :: S_112) = true := by decide +kernel
theorem c_113 : A_ (K_113 :: S_113) = true := by decide +kernel
theorem c_114 : A_ (K_114 :: S_114) = true := by decide +kernel
theorem c_115 : A_ (K_115 :: S_115) = true := by decide +kernel
theorem c_116 : A_ (K_116 :: S_116) = true := by decide +kernel
theorem c_117 : A_ (K_117 :: S_117) = true := by decide +kernel
theorem c_118 : A_ (K_118 :: S_118) = true := by decide +kernel
theorem c_119 : A_ (K_119 :: S_119) = true := by decide +kernel
theorem c_120 : A_ (K_120 :: S_120) = true := by decide +kernel
theorem c_121 : A_ (K_121 :: S_121) = true := by decide +kernel
theorem c_122 : A_ (K_122 :: S_122) = true := by decide +kernel
theorem c_123 : A_ (K_123 :: S_123) = true := by decide +kernel
theorem c_124 : A_ (K_124 :: S_124) = true := by decide +kernel
theorem c_125 : A_ (K_125 :: S_125) = true := by decide +kernel
theorem c_126 : A_ (K_126 :: S_126) = true := by decide +kernel
theorem c_127 : A_ (K_127 :: S_127) = true := by decide +kernel
theorem c_128 : A_ (K_128 :: S_128) = true := by decide +kernel
theorem c_129 : A_ (K_129 :: S_129) = true := by decide +kernel
theorem c_130 : A_ (K_130 :: S_130) = true := by decide +kernel
theorem c_131 : A_ (K_131 :: S_131) = true := by decide +kernel
theorem c_132 : A_ (K_132 :: S_132) = true := by decide +kernel
theorem c_133 : A_ (K_133 :: S_133) = true := by decide +kernel
theorem c_134 : A_ (K_134 :: S_134) = true := by decide +kernel
theorem c_135 : A_ (K_135 :: S_135) = true := by decide +kernel
theorem c_136 : A_ (K_136 :: S_136) = true := by decide +kernel
theorem c_137 : A_ (K_137 :: S_137) = true := by decide +kernel
theorem c_138 : A_ (K_138 :: S_138) = true := by decide +kernel
theorem c_139 : A_ (K_139 :: S_139) = true := by decide +kernel
theorem c_140 : A_ (K_140 :: S_140) = true := by decide +kernel
theorem c_141 : A_ (K_141 :: S_141) = true := by decide +kernel
theorem c_142 : A_ (K_142 :: S_142) = true := by decide +kernel
theorem c_143 : A_ (K_143 :: S_143) = true := by decide +kernel
theorem c_144 : A_ (K_144 :: S_144) = true := by decide +kernel
theorem c_145 : A_ (K_145 :: S_145) = true := by decide +kernel
theorem c_146 : A_ (K_146 :: S_146) = true := by decide +kernel
theorem c_147 : A_ (K_147 :: S_147) = true := by decide +kernel
theorem c_148 : A_ (K_148 :: S_148) = true := by decide +kernel
theorem c_149 : A_ (K_149 :: S_149) = true := by decide +kernel
theorem c_150 : A_ (K_150 :: S_150) = true := by decide +kernel
theorem c_151 : A_ (K_151 :: S_151) = true := by decide +kernel
theorem c_152 : A_ (K_152 :: S_152) = true := by decide +kernel
theorem c_153 : A_ (K_153 :: S_153) = true := by decide +kernel
theorem c_154 : A_ (K_154 :: S_154) = true := by decide +kernel
theorem c_155 : A_ (K_155 :: S_155) = true := by decide +kernel
theorem c_156 : A_ (K_156 :: S_156) = true := by decide +kernel
theorem c_157 : A_ (K_157 :: S_157) = true := by decide +kernel
theorem c_158 : A_ (K_158 :: S_158) = true := by decide +kernel
theorem c_159 : A_ (K_159 :: S_159) = true := by decide +kernel
theorem c_160 : A_ (K_160 :: S_160) = true := by decide +kernel
theorem c_161 : A_ (K_161 :: S_161) = true := by decide +kernel
theorem c_162 : A_ (K_162 :: S_162) = true := by decide +kernel
theorem c_163 : A_ (K_163 :: S_163) = true := by decide +kernel
theorem c_164 : A_ (K_164 :: S_164) = true := by decide +kernel
theorem c_165 : A_ (K_165 :: S_165) = true := by decide +kernel
theorem c_166 : A_ (K_166 :: S_166) = true := by decide +kernel
theorem c_167 : A_ (K_167 :: S_167) = true := by decide +kernel
theorem c_168 : A_ (K_168 :: S_168) = true := by decide +kernel
theorem c_169 : A_ (K_169 :: S_169) = true := by decide +kernel
theorem c_170 : A_ (K_170 :: S_170) = true := by decide +kernel
theorem c_171 : A_ (K_171 :: S_171) = true := by decide +kernel
theorem c_172 : A_ (K_172 :: S_172) = true := by decide +kernel
theorem c_173 : A_ (K_173 :: S_173) = true := by decide +kernel
theorem c_174 : A_ (K_174 :: S_174) = true := by decide +kernel
theorem c_175 : A_ (K_175 :: S_175) = true := by decide +kernel
theorem c_176 : A_ (K_176 :: S_176) = true := by decide +kernel
theorem c_177 : A_ (K_177 :: S_177) = true := by decide +kernel
theorem c_178 : A_ (K_178 :: S_178) = true := by decide +kernel
theorem c_179 : A_ (K_179 :: S_179) = true := by decide +kernel
theorem c_180 : A_ (K_180 :: S_180) = true := by decide +kernel
theorem c_181 : A_ (K_181 :: S_181) = true := by decide +kernel
theorem c_182 : A_ (K_182 :: S_182) = true := by decide +kernel
theorem c_183 : A_ (K_183 :: S_183) = true := by decide +kernel
theorem c_184 : A_ (K_184 :: S_184) = true := by decide +kernel
theorem c_185 : A_ (K_185 :: S_185) = true := by decide +kernel
theorem c_186 : A_ (K_186 :: S_186) = true := by decide +kernel
theorem c_187 : A_ (K_187 :: S_187) = true := by decide +kernel
theorem c_188 : A_ (K_188 :: S_188) = true := by decide +kernel
theorem c_189 : A_ (K_189 :: S_189) = true := by decide +kernel
theorem c_190 : A_ (K_190 :: S_190) = true := by decide +kernel
theorem c_191 : A_ (K_191 :: S_191) = true := by decide +kernel
theorem c_192 : A_ (K_192 :: S_192) = true := by decide +kernel
theorem c_193 : A_ (K_193 :: S_193) = true := by decide +kernel
theorem c_194 : A_ (K_194 :: S_194) = true := by decide +kernel
theorem c_195 : A_ (K_195 :: S_195) = true := by decide +kernel
theorem c_196 : A_ (K_196 :: S_196) = true := by decide +kernel
theorem c_197 : A_ (K_197 :: S_197) = true := by decide +kernel
theorem c_198 : A_ (K_198 :: S_198) = true := by decide +kernel
theorem c_199 : A_ (K_199 :: S_199) = true := by decide +kernel
theorem c_200 : A_ (K_200 :: S_200) = true := by decide +kernel
theorem c_201 : A_ (K_201 :: S_201) = true := by decide +kernel
theorem c_202 : A_ (K_202 :: S_202) = true := by decide +kernel
theorem c_203 : A_ (K_203 :: S_203) = true := by decide +kernel
theorem c_204 : A_ (K_204 :: S_204) = true := by decide +kernel
theorem c_205 : A_ (K_205 :: S_205) = true := by decide +kernel
theorem c_206 : A_ (K_206 :: S_206) = true := by decide +kernel
theorem c_207 : A_ (K_207 :: S_207) = true := by decide +kernel
theorem c_208 : A_ (K_208 :: S_208) = true := by decide +kernel
theorem c_209 : A_ (K_209 :: S_209) = true := by decide +kernel
theorem c_210 : A_ (K_210 :: S_210) = true := by decide +kernel
theorem c_211 : A_ (K_211 :: S_211) = true := by decide +kernel
theorem c_212 : A_ (K_212 :: S_212) = true := by decide +kernel
theorem c_213 : A_ (K_213 :: S_213) = true := by decide +kernel
theorem c_214 : A_ (K_214 :: S_214) = true := by decide +kernel
theorem c_215 : A_ (K_215 :: S_215) = true := by decide +kernel
theorem c_216 : A_ (K_216 :: S_216) = true := by decide +kernel
theorem c_217 : A_ (K_217 :: S_217) = true := by decide +kernel
theorem c_218 : A_ (K_218 :: S_218) = true := by decide +kernel
theorem c_219 : A_ (K_219 :: S_219) = true := by decide +kernel
theorem c_220 : A_ (K_220 :: S_220) = true := by decide +kernel
theorem c_221 : A_ (K_221 :: S_221) = true := by decide +kernel
theorem c_222 : A_ (K_222 :: S_222) = true := by decide +kernel
theorem c_223 : A_ (K_223 :: S_223) = true := by decide +kernel
theorem c_224 : A_ (K_224 :: S_224) = true := by decide +kernel
theorem c_225 : A_ (K_225 :: S_225) = true := by decide +kernel
theorem c_226 : A_ (K_226 :: S_226) = true := by decide +kernel
theorem c_227 : A_ (K_227 :: S_227) = true := by decide +kernel
theorem c_228 : A_ (K_228 :: S_228) = true := by decide +kernel
theorem c_229 : A_ (K_229 :: S_229) = true := by decide +kernel
theorem c_230 : A_ (K_230 :: S_230) = true := by decide +kernel
theorem c_231 : A_ (K_231 :: S_231) = true := by decide +kernel
theorem c_232 : A_ (K_232 :: S_232) = true := by decide +kernel
theorem c_233 : A_ (K_233 :: S_233) = true := by decide +kernel
theorem c_234 : A_ (K_234 :: S_234) = true := by decide +kernel
theorem c_235 : A_ (K_235 :: S_235) = true := by decide +kernel
theorem c_236 : A_ (K_236 :: S_236) = true := by decide +kernel
theorem c_237 : A_ (K_237 :: S_237) = true := by decide +kernel
theorem c_238 : A_ (K_238 :: S_238) = true := by decide +kernel
theorem c_239 : A_ (K_239 :: S_239) = true := by decide +kernel
theorem c_240 : A_ (K_240 :: S_240) = true := by decide +kernel
theorem c_241 : A_ (K_241 :: S_241) = true := by decide +kernel
theorem c_242 : A_ (K_242 :: S_242) = true := by decide +kernel
theorem c_243 : A_ (K_243 :: S_243) = true := by decide +kernel
theorem c_244 : A_ (K_244 :: S_244) = true := by decide +kernel
theorem c_245 : A_ (K_245 :: S_245) = true := by decide +kernel
theorem c_246 : A_ (K_246 :: S_246) = true := by decide +kernel
theorem c_247 : A_ (K_247 :: S_247) = true := by decide +kernel
theorem c_248 : A_ (K_248 :: S_248) = true := by decide +kernel
theorem c_249 : A_ (K_249 :: S_249) = true := by decide +kernel
theorem c_250 : A_ (K_250 :: S_250) = true := by decide +kernel
theorem c_251 : A_ (K_251 :: S_251) = true := by decide +kernel
theorem c_252 : A_ (K_252 :: S_252) = true := by decide +kernel
theorem c_253 : A_ (K_253 :: S_253) = true := by decide +kernel
theorem c_254 : A_ (K_254 :: S_254) = true := by decide +kernel
theorem c_255 : A_ (K_255 :: S_255) = true := by decide +kernel
theorem c_256 : A_ (K_256 :: S_256) = true := by decide +kernel
theorem c_257 : A_ (K_257 :: S_257) = true := by decide +kernel
theorem c_258 : A_ (K_258 :: S_258) = true := by decide +kernel
theorem c_259 : A_ (K_259 :: S_259) = true := by decide +kernel
theorem c_260 : A_ (K_260 :: S_260) = true := by decide +kernel
theorem c_261 : A_ (K_261 :: S_261) = true := by decide +kernel
theorem c_262 : A_ (K_262 :: S_262) = true := by decide +kernel
theorem c_263 : A_ (K_263 :: S_263) = true := by decide +kernel
theorem c_264 : A_ (K_264 :: S_264) = true := by decide +kernel
theorem c_265 : A_ (K_265 :: S_265) = true := by decide +kernel
theorem c_266 : A_ (K_266 :: S_266) = true := by decide +kernel
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_0 c_0) (acs c_1).1 (ok_ofL S_1 (acs c_1).2)) (acs c_2).1 (ok_nd (ok_ofL S_2 (acs c_2).2) (acs c_3).1 (ok_ofL S_3 (acs c_3).2))) (acs c_4).1 (ok_nd (ok_nd (ok_ofL S_4 (acs c_4).2) (acs c_5).1 (ok_ofL S_5 (acs c_5).2)) (acs c_6).1 (ok_nd (ok_ofL S_6 (acs c_6).2) (acs c_7).1 (ok_ofL S_7 (acs c_7).2)))) (acs c_8).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_8 (acs c_8).2) (acs c_9).1 (ok_ofL S_9 (acs c_9).2)) (acs c_10).1 (ok_nd (ok_ofL S_10 (acs c_10).2) (acs c_11).1 (ok_ofL S_11 (acs c_11).2))) (acs c_12).1 (ok_nd (ok_nd (ok_ofL S_12 (acs c_12).2) (acs c_13).1 (ok_ofL S_13 (acs c_13).2)) (acs c_14).1 (ok_nd (ok_ofL S_14 (acs c_14).2) (acs c_15).1 (ok_ofL S_15 (acs c_15).2))))) (acs c_16).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_16 (acs c_16).2) (acs c_17).1 (ok_ofL S_17 (acs c_17).2)) (acs c_18).1 (ok_nd (ok_ofL S_18 (acs c_18).2) (acs c_19).1 (ok_ofL S_19 (acs c_19).2))) (acs c_20).1 (ok_nd (ok_nd (ok_ofL S_20 (acs c_20).2) (acs c_21).1 (ok_ofL S_21 (acs c_21).2)) (acs c_22).1 (ok_nd (ok_ofL S_22 (acs c_22).2) (acs c_23).1 (ok_ofL S_23 (acs c_23).2)))) (acs c_24).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_24 (acs c_24).2) (acs c_25).1 (ok_ofL S_25 (acs c_25).2)) (acs c_26).1 (ok_nd (ok_ofL S_26 (acs c_26).2) (acs c_27).1 (ok_ofL S_27 (acs c_27).2))) (acs c_28).1 (ok_nd (ok_nd (ok_ofL S_28 (acs c_28).2) (acs c_29).1 (ok_ofL S_29 (acs c_29).2)) (acs c_30).1 (ok_nd (ok_ofL S_30 (acs c_30).2) (acs c_31).1 (ok_nd (ok_ofL S_31 (acs c_31).2) (acs c_32).1 (ok_ofL S_32 (acs c_32).2))))))) (acs c_33).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_33 (acs c_33).2) (acs c_34).1 (ok_ofL S_34 (acs c_34).2)) (acs c_35).1 (ok_nd (ok_ofL S_35 (acs c_35).2) (acs c_36).1 (ok_ofL S_36 (acs c_36).2))) (acs c_37).1 (ok_nd (ok_nd (ok_ofL S_37 (acs c_37).2) (acs c_38).1 (ok_ofL S_38 (acs c_38).2)) (acs c_39).1 (ok_nd (ok_ofL S_39 (acs c_39).2) (acs c_40).1 (ok_ofL S_40 (acs c_40).2)))) (acs c_41).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_41 (acs c_41).2) (acs c_42).1 (ok_ofL S_42 (acs c_42).2)) (acs c_43).1 (ok_nd (ok_ofL S_43 (acs c_43).2) (acs c_44).1 (ok_ofL S_44 (acs c_44).2))) (acs c_45).1 (ok_nd (ok_nd (ok_ofL S_45 (acs c_45).2) (acs c_46).1 (ok_ofL S_46 (acs c_46).2)) (acs c_47).1 (ok_nd (ok_ofL S_47 (acs c_47).2) (acs c_48).1 (ok_ofL S_48 (acs c_48).2))))) (acs c_49).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_49 (acs c_49).2) (acs c_50).1 (ok_ofL S_50 (acs c_50).2)) (acs c_51).1 (ok_nd (ok_ofL S_51 (acs c_51).2) (acs c_52).1 (ok_ofL S_52 (acs c_52).2))) (acs c_53).1 (ok_nd (ok_nd (ok_ofL S_53 (acs c_53).2) (acs c_54).1 (ok_ofL S_54 (acs c_54).2)) (acs c_55).1 (ok_nd (ok_ofL S_55 (acs c_55).2) (acs c_56).1 (ok_ofL S_56 (acs c_56).2)))) (acs c_57).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_57 (acs c_57).2) (acs c_58).1 (ok_ofL S_58 (acs c_58).2)) (acs c_59).1 (ok_nd (ok_ofL S_59 (acs c_59).2) (acs c_60).1 (ok_ofL S_60 (acs c_60).2))) (acs c_61).1 (ok_nd (ok_nd (ok_ofL S_61 (acs c_61).2) (acs c_62).1 (ok_ofL S_62 (acs c_62).2)) (acs c_63).1 (ok_nd (ok_ofL S_63 (acs c_63).2) (acs c_64).1 (ok_nd (ok_ofL S_64 (acs c_64).2) (acs c_65).1 (ok_ofL S_65 (acs c_65).2)))))))) (acs c_66).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_66 (acs c_66).2) (acs c_67).1 (ok_ofL S_67 (acs c_67).2)) (acs c_68).1 (ok_nd (ok_ofL S_68 (acs c_68).2) (acs c_69).1 (ok_ofL S_69 (acs c_69).2))) (acs c_70).1 (ok_nd (ok_nd (ok_ofL S_70 (acs c_70).2) (acs c_71).1 (ok_ofL S_71 (acs c_71).2)) (acs c_72).1 (ok_nd (ok_ofL S_72 (acs c_72).2) (acs c_73).1 (ok_ofL S_73 (acs c_73).2)))) (acs c_74).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_74 (acs c_74).2) (acs c_75).1 (ok_ofL S_75 (acs c_75).2)) (acs c_76).1 (ok_nd (ok_ofL S_76 (acs c_76).2) (acs c_77).1 (ok_ofL S_77 (acs c_77).2))) (acs c_78).1 (ok_nd (ok_nd (ok_ofL S_78 (acs c_78).2) (acs c_79).1 (ok_ofL S_79 (acs c_79).2)) (acs c_80).1 (ok_nd (ok_ofL S_80 (acs c_80).2) (acs c_81).1 (ok_ofL S_81 (acs c_81).2))))) (acs c_82).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_82 (acs c_82).2) (acs c_83).1 (ok_ofL S_83 (acs c_83).2)) (acs c_84).1 (ok_nd (ok_ofL S_84 (acs c_84).2) (acs c_85).1 (ok_ofL S_85 (acs c_85).2))) (acs c_86).1 (ok_nd (ok_nd (ok_ofL S_86 (acs c_86).2) (acs c_87).1 (ok_ofL S_87 (acs c_87).2)) (acs c_88).1 (ok_nd (ok_ofL S_88 (acs c_88).2) (acs c_89).1 (ok_ofL S_89 (acs c_89).2)))) (acs c_90).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_90 (acs c_90).2) (acs c_91).1 (ok_ofL S_91 (acs c_91).2)) (acs c_92).1 (ok_nd (ok_ofL S_92 (acs c_92).2) (acs c_93).1 (ok_ofL S_93 (acs c_93).2))) (acs c_94).1 (ok_nd (ok_nd (ok_ofL S_94 (acs c_94).2) (acs c_95).1 (ok_ofL S_95 (acs c_95).2)) (acs c_96).1 (ok_nd (ok_ofL S_96 (acs c_96).2) (acs c_97).1 (ok_nd (ok_ofL S_97 (acs c_97).2) (acs c_98).1 (ok_ofL S_98 (acs c_98).2))))))) (acs c_99).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_99 (acs c_99).2) (acs c_100).1 (ok_ofL S_100 (acs c_100).2)) (acs c_101).1 (ok_nd (ok_ofL S_101 (acs c_101).2) (acs c_102).1 (ok_ofL S_102 (acs c_102).2))) (acs c_103).1 (ok_nd (ok_nd (ok_ofL S_103 (acs c_103).2) (acs c_104).1 (ok_ofL S_104 (acs c_104).2)) (acs c_105).1 (ok_nd (ok_ofL S_105 (acs c_105).2) (acs c_106).1 (ok_ofL S_106 (acs c_106).2)))) (acs c_107).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_107 (acs c_107).2) (acs c_108).1 (ok_ofL S_108 (acs c_108).2)) (acs c_109).1 (ok_nd (ok_ofL S_109 (acs c_109).2) (acs c_110).1 (ok_ofL S_110 (acs c_110).2))) (acs c_111).1 (ok_nd (ok_nd (ok_ofL S_111 (acs c_111).2) (acs c_112).1 (ok_ofL S_112 (acs c_112).2)) (acs c_113).1 (ok_nd (ok_ofL S_113 (acs c_113).2) (acs c_114).1 (ok_nd (ok_ofL S_114 (acs c_114).2) (acs c_115).1 (ok_ofL S_115 (acs c_115).2)))))) (acs c_116).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_116 (acs c_116).2) (acs c_117).1 (ok_ofL S_117 (acs c_117).2)) (acs c_118).1 (ok_nd (ok_ofL S_118 (acs c_118).2) (acs c_119).1 (ok_ofL S_119 (acs c_119).2))) (acs c_120).1 (ok_nd (ok_nd (ok_ofL S_120 (acs c_120).2) (acs c_121).1 (ok_ofL S_121 (acs c_121).2)) (acs c_122).1 (ok_nd (ok_ofL S_122 (acs c_122).2) (acs c_123).1 (ok_ofL S_123 (acs c_123).2)))) (acs c_124).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_124 (acs c_124).2) (acs c_125).1 (ok_ofL S_125 (acs c_125).2)) (acs c_126).1 (ok_nd (ok_ofL S_126 (acs c_126).2) (acs c_127).1 (ok_ofL S_127 (acs c_127).2))) (acs c_128).1 (ok_nd (ok_nd (ok_ofL S_128 (acs c_128).2) (acs c_129).1 (ok_ofL S_129 (acs c_129).2)) (acs c_130).1 (ok_nd (ok_ofL S_130 (acs c_130).2) (acs c_131).1 (ok_nd (ok_ofL S_131 (acs c_131).2) (acs c_132).1 (ok_ofL S_132 (acs c_132).2))))))))) (acs c_133).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_133 (acs c_133).2) (acs c_134).1 (ok_ofL S_134 (acs c_134).2)) (acs c_135).1 (ok_nd (ok_ofL S_135 (acs c_135).2) (acs c_136).1 (ok_ofL S_136 (acs c_136).2))) (acs c_137).1 (ok_nd (ok_nd (ok_ofL S_137 (acs c_137).2) (acs c_138).1 (ok_ofL S_138 (acs c_138).2)) (acs c_139).1 (ok_nd (ok_ofL S_139 (acs c_139).2) (acs c_140).1 (ok_ofL S_140 (acs c_140).2)))) (acs c_141).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_141 (acs c_141).2) (acs c_142).1 (ok_ofL S_142 (acs c_142).2)) (acs c_143).1 (ok_nd (ok_ofL S_143 (acs c_143).2) (acs c_144).1 (ok_ofL S_144 (acs c_144).2))) (acs c_145).1 (ok_nd (ok_nd (ok_ofL S_145 (acs c_145).2) (acs c_146).1 (ok_ofL S_146 (acs c_146).2)) (acs c_147).1 (ok_nd (ok_ofL S_147 (acs c_147).2) (acs c_148).1 (ok_ofL S_148 (acs c_148).2))))) (acs c_149).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_149 (acs c_149).2) (acs c_150).1 (ok_ofL S_150 (acs c_150).2)) (acs c_151).1 (ok_nd (ok_ofL S_151 (acs c_151).2) (acs c_152).1 (ok_ofL S_152 (acs c_152).2))) (acs c_153).1 (ok_nd (ok_nd (ok_ofL S_153 (acs c_153).2) (acs c_154).1 (ok_ofL S_154 (acs c_154).2)) (acs c_155).1 (ok_nd (ok_ofL S_155 (acs c_155).2) (acs c_156).1 (ok_ofL S_156 (acs c_156).2)))) (acs c_157).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_157 (acs c_157).2) (acs c_158).1 (ok_ofL S_158 (acs c_158).2)) (acs c_159).1 (ok_nd (ok_ofL S_159 (acs c_159).2) (acs c_160).1 (ok_ofL S_160 (acs c_160).2))) (acs c_161).1 (ok_nd (ok_nd (ok_ofL S_161 (acs c_161).2) (acs c_162).1 (ok_ofL S_162 (acs c_162).2)) (acs c_163).1 (ok_nd (ok_ofL S_163 (acs c_163).2) (acs c_164).1 (ok_nd (ok_ofL S_164 (acs c_164).2) (acs c_165).1 (ok_ofL S_165 (acs c_165).2))))))) (acs c_166).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_166 (acs c_166).2) (acs c_167).1 (ok_ofL S_167 (acs c_167).2)) (acs c_168).1 (ok_nd (ok_ofL S_168 (acs c_168).2) (acs c_169).1 (ok_ofL S_169 (acs c_169).2))) (acs c_170).1 (ok_nd (ok_nd (ok_ofL S_170 (acs c_170).2) (acs c_171).1 (ok_ofL S_171 (acs c_171).2)) (acs c_172).1 (ok_nd (ok_ofL S_172 (acs c_172).2) (acs c_173).1 (ok_ofL S_173 (acs c_173).2)))) (acs c_174).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_174 (acs c_174).2) (acs c_175).1 (ok_ofL S_175 (acs c_175).2)) (acs c_176).1 (ok_nd (ok_ofL S_176 (acs c_176).2) (acs c_177).1 (ok_ofL S_177 (acs c_177).2))) (acs c_178).1 (ok_nd (ok_nd (ok_ofL S_178 (acs c_178).2) (acs c_179).1 (ok_ofL S_179 (acs c_179).2)) (acs c_180).1 (ok_nd (ok_ofL S_180 (acs c_180).2) (acs c_181).1 (ok_nd (ok_ofL S_181 (acs c_181).2) (acs c_182).1 (ok_ofL S_182 (acs c_182).2)))))) (acs c_183).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_183 (acs c_183).2) (acs c_184).1 (ok_ofL S_184 (acs c_184).2)) (acs c_185).1 (ok_nd (ok_ofL S_185 (acs c_185).2) (acs c_186).1 (ok_ofL S_186 (acs c_186).2))) (acs c_187).1 (ok_nd (ok_nd (ok_ofL S_187 (acs c_187).2) (acs c_188).1 (ok_ofL S_188 (acs c_188).2)) (acs c_189).1 (ok_nd (ok_ofL S_189 (acs c_189).2) (acs c_190).1 (ok_ofL S_190 (acs c_190).2)))) (acs c_191).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_191 (acs c_191).2) (acs c_192).1 (ok_ofL S_192 (acs c_192).2)) (acs c_193).1 (ok_nd (ok_ofL S_193 (acs c_193).2) (acs c_194).1 (ok_ofL S_194 (acs c_194).2))) (acs c_195).1 (ok_nd (ok_nd (ok_ofL S_195 (acs c_195).2) (acs c_196).1 (ok_ofL S_196 (acs c_196).2)) (acs c_197).1 (ok_nd (ok_ofL S_197 (acs c_197).2) (acs c_198).1 (ok_nd (ok_ofL S_198 (acs c_198).2) (acs c_199).1 (ok_ofL S_199 (acs c_199).2)))))))) (acs c_200).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_200 (acs c_200).2) (acs c_201).1 (ok_ofL S_201 (acs c_201).2)) (acs c_202).1 (ok_nd (ok_ofL S_202 (acs c_202).2) (acs c_203).1 (ok_ofL S_203 (acs c_203).2))) (acs c_204).1 (ok_nd (ok_nd (ok_ofL S_204 (acs c_204).2) (acs c_205).1 (ok_ofL S_205 (acs c_205).2)) (acs c_206).1 (ok_nd (ok_ofL S_206 (acs c_206).2) (acs c_207).1 (ok_ofL S_207 (acs c_207).2)))) (acs c_208).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_208 (acs c_208).2) (acs c_209).1 (ok_ofL S_209 (acs c_209).2)) (acs c_210).1 (ok_nd (ok_ofL S_210 (acs c_210).2) (acs c_211).1 (ok_ofL S_211 (acs c_211).2))) (acs c_212).1 (ok_nd (ok_nd (ok_ofL S_212 (acs c_212).2) (acs c_213).1 (ok_ofL S_213 (acs c_213).2)) (acs c_214).1 (ok_nd (ok_ofL S_214 (acs c_214).2) (acs c_215).1 (ok_ofL S_215 (acs c_215).2))))) (acs c_216).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_216 (acs c_216).2) (acs c_217).1 (ok_ofL S_217 (acs c_217).2)) (acs c_218).1 (ok_nd (ok_ofL S_218 (acs c_218).2) (acs c_219).1 (ok_ofL S_219 (acs c_219).2))) (acs c_220).1 (ok_nd (ok_nd (ok_ofL S_220 (acs c_220).2) (acs c_221).1 (ok_ofL S_221 (acs c_221).2)) (acs c_222).1 (ok_nd (ok_ofL S_222 (acs c_222).2) (acs c_223).1 (ok_ofL S_223 (acs c_223).2)))) (acs c_224).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_224 (acs c_224).2) (acs c_225).1 (ok_ofL S_225 (acs c_225).2)) (acs c_226).1 (ok_nd (ok_ofL S_226 (acs c_226).2) (acs c_227).1 (ok_ofL S_227 (acs c_227).2))) (acs c_228).1 (ok_nd (ok_nd (ok_ofL S_228 (acs c_228).2) (acs c_229).1 (ok_ofL S_229 (acs c_229).2)) (acs c_230).1 (ok_nd (ok_ofL S_230 (acs c_230).2) (acs c_231).1 (ok_nd (ok_ofL S_231 (acs c_231).2) (acs c_232).1 (ok_ofL S_232 (acs c_232).2))))))) (acs c_233).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_233 (acs c_233).2) (acs c_234).1 (ok_ofL S_234 (acs c_234).2)) (acs c_235).1 (ok_nd (ok_ofL S_235 (acs c_235).2) (acs c_236).1 (ok_ofL S_236 (acs c_236).2))) (acs c_237).1 (ok_nd (ok_nd (ok_ofL S_237 (acs c_237).2) (acs c_238).1 (ok_ofL S_238 (acs c_238).2)) (acs c_239).1 (ok_nd (ok_ofL S_239 (acs c_239).2) (acs c_240).1 (ok_ofL S_240 (acs c_240).2)))) (acs c_241).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_241 (acs c_241).2) (acs c_242).1 (ok_ofL S_242 (acs c_242).2)) (acs c_243).1 (ok_nd (ok_ofL S_243 (acs c_243).2) (acs c_244).1 (ok_ofL S_244 (acs c_244).2))) (acs c_245).1 (ok_nd (ok_nd (ok_ofL S_245 (acs c_245).2) (acs c_246).1 (ok_ofL S_246 (acs c_246).2)) (acs c_247).1 (ok_nd (ok_ofL S_247 (acs c_247).2) (acs c_248).1 (ok_nd (ok_ofL S_248 (acs c_248).2) (acs c_249).1 (ok_ofL S_249 (acs c_249).2)))))) (acs c_250).1 (ok_nd (ok_nd (ok_nd (ok_nd (ok_ofL S_250 (acs c_250).2) (acs c_251).1 (ok_ofL S_251 (acs c_251).2)) (acs c_252).1 (ok_nd (ok_ofL S_252 (acs c_252).2) (acs c_253).1 (ok_ofL S_253 (acs c_253).2))) (acs c_254).1 (ok_nd (ok_nd (ok_ofL S_254 (acs c_254).2) (acs c_255).1 (ok_ofL S_255 (acs c_255).2)) (acs c_256).1 (ok_nd (ok_ofL S_256 (acs c_256).2) (acs c_257).1 (ok_ofL S_257 (acs c_257).2)))) (acs c_258).1 (ok_nd (ok_nd (ok_nd (ok_ofL S_258 (acs c_258).2) (acs c_259).1 (ok_ofL S_259 (acs c_259).2)) (acs c_260).1 (ok_nd (ok_ofL S_260 (acs c_260).2) (acs c_261).1 (ok_ofL S_261 (acs c_261).2))) (acs c_262).1 (ok_nd (ok_nd (ok_ofL S_262 (acs c_262).2) (acs c_263).1 (ok_ofL S_263 (acs c_263).2)) (acs c_264).1 (ok_nd (ok_ofL S_264 (acs c_264).2) (acs c_265).1 (ok_nd (ok_ofL S_265 (acs c_265).2) (acs c_266).1 (ok_ofL S_266 (acs c_266).2))))))))))
end
set_option maxRecDepth 100000 in
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213016027577747584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 9 10 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨pt 6 7, pt 6 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)
end PEqualNP.Outside.V_meta_78587__k10_aux
theorem PEqualNP.Outside.V_meta_78587__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213016027577747584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213016027577747584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_78587__k10_aux.upper, PEqualNP.Outside.V_meta_78587__k10_aux.lower⟩
