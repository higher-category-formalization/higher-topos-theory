module

public import Examples.StrictChunkIncomingCore

/-!
# The padded factorization of an outgoing arrow (Hub #3400)

For [HTT A.3.4.1(a)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903), consider an
equivariant functor `F : X ⥤ Y` out of a two-component thin groupoid `X` into a thin category `Y`.
The raw middle objects are `X ⊕ (Bool × {(x, y, φ) | φ : F(x) ≅ y})`, where `(g, x, y, φ)` is an
isomorphic copy of `g · x` projecting to `g · y` via `φ` (or `B(φ)` when `g = true`), with left
translation on the free `Bool` coordinate. Padding with the center `T = X` keeps the middle in the
unequal-component chunk whenever the arity gap holds.

We prove:
- `factorization`: `incl ⋙ proj = F`, `incl` is injective on objects and an explicit categorical
  equivalence (`equivalence : d.X ≌ d.Z R`), and `proj` satisfies the folk fibration condition
  `IsIsofibration`.
- `projective_lift`: `incl` lifts strictly and equivariantly against **every** equivariant
  `IsIsofibration` `Q : K ⥤ L`, without assuming thinness of either test category `K` or `L`.
- `onCore` and `onNerve`: mapping-groupoid functoriality (lifting invertible natural
  transformations from the source/center maps) and compatibility with composition, the action, and
  both factorization legs on ordinary nerves.

This establishes the single-arrow outgoing step; product-fan assembly is in
`Examples.StrictChunkOutgoingFan`. We do not construct a general model structure or coherent nerve.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

namespace HigherToposTheory.Examples.UnequalComponents.Padding.Outgoing

noncomputable section

universe u u₁ u₂ v v₁ v₂

/-- Folk-model fibration criterion on categories: any isomorphism out of an image object lifts
with prescribed source and exact target and image after `eqToIso`. -/
def IsIsofibration {K : Type u₁} {L : Type u₂} [Category.{v₁} K] [Category.{v₂} L]
    (Q : K ⥤ L) : Prop :=
  ∀ {k : K} {l : L} (e : Q.obj k ≅ l),
    ∃ (k' : K) (h : Q.obj k' = l) (d : k ≅ k'), Q.mapIso d ≪≫ eqToIso h = e

/-- Every folk trivial fibration (surjective on objects and fully faithful) is an isofibration. -/
theorem isofibration_of_surjective_ff {K : Type u₁} {L : Type u₂}
    [Category.{v₁} K] [Category.{v₂} L] (Q : K ⥤ L) [Q.Full] [Q.Faithful]
    (surj : Function.Surjective Q.obj) : IsIsofibration Q := by
  intro k l e
  obtain ⟨k', hk'⟩ := surj l
  let e' : Q.obj k ≅ Q.obj k' := e ≪≫ eqToIso hk'.symm
  let d : k ≅ k' :=
    { hom := Q.preimage e'.hom
      inv := Q.preimage e'.inv
      hom_inv_id := Q.map_injective (by simp [e'])
      inv_hom_id := Q.map_injective (by simp [e']) }
  refine ⟨k', hk', d, Iso.ext ?_⟩
  simp [d, e']

/-- Universe-polymorphic orbit-wise choice extension for `Obj R Bool D`, allowing choice targets
in arbitrary universes (for example isomorphism bundles of non-small test categories). -/
private theorem extend_choices_univ {R : Arities.{u}} {D : Middle.{u}} {α : Type v}
    {f : Square D D} (sq : comp f f = identity D)
    (actK : α → α) (inv : ∀ k, actK (actK k) = k) (allowed : Obj R Bool D → α → Prop)
    (stable : ∀ x k, allowed x k → allowed (generator f x) (actK k))
    (base : D.Z → α) (comm : ∀ z, base (f.raw z) = actK (base z))
    (ok : ∀ z, allowed (Obj.old z) (base z)) (avail : ∀ x, ∃ k, allowed x k) :
    ∃ lift : Obj R Bool D → α, (∀ z, lift (Obj.old z) = base z) ∧ (∀ x, allowed x (lift x)) ∧
      ∀ x, lift (generator f x) = actK (lift x) := by
  obtain ⟨pick, hp⟩ := Classical.axiomOfChoice avail
  let lift (x : Obj R Bool D) := match coordinate x with
    | none => base (original x)
    | some false => pick x
    | some true => actK (pick (generator f x))
  refine ⟨lift, fun _ ↦ rfl, ?_, ?_⟩
  · intro x
    unfold lift
    split
    · rename_i e
      cases x with
      | old z => exact ok z
      | copy => cases e
    · exact hp _
    · have h := stable _ _ (hp (generator f x))
      rwa [generator_sq sq] at h
  · intro x
    unfold lift
    rw [coordinate_generator sq]
    cases coordinate x with
    | none => exact (congrArg base (original_map f Bool.not x)).trans (comm _)
    | some b =>
      cases b <;> simp only [Option.map, Bool.not_false, Bool.not_true, generator_sq sq, inv]

structure Output where
  X : Type u
  Y : Type u
  [catX : SmallCategory X]
  [catY : SmallCategory Y]
  [thinX : Quiver.IsThin X]
  [thinY : Quiver.IsThin Y]
  F : X ⥤ Y
  A : X ⥤ X
  B : Y ⥤ Y
  aa : A ⋙ A = 𝟭 X
  bb : B ⋙ B = 𝟭 Y
  comm : A ⋙ F = F ⋙ B
  p : X → Bool
  surj : Function.Surjective p
  hc : ∀ i j : X, Nonempty (i ⟶ j) ↔ p i = p j
  unequal : Unequal p

attribute [instance] Output.catX Output.catY Output.thinX Output.thinY

namespace Output

variable (d e k : Output.{u}) (R : Arities.{u})

theorem fixed (x : d.X) : d.p (d.A.obj x) = d.p x := by
  refine involution_preserves_component d.unequal (f := d.A.obj) ?_ (congr_obj d.aa) x
  intro i j h
  obtain ⟨a⟩ := (d.hc i j).mpr h
  exact (d.hc _ _).mp ⟨d.A.map a⟩

/-- Triples `(x, y, φ : F(x) ≅ y)` indexing the walking-isomorphism copies. -/
abbrev Path : Type u :=
  Σ (x : d.X) (y : d.Y), d.F.obj x ≅ y

abbrev Raw : Type u :=
  d.X ⊕ (Bool × d.Path)

def baseX : d.Raw → d.X
  | .inl x => x
  | .inr (false, ⟨x, _, _⟩) => x
  | .inr (true, ⟨x, _, _⟩) => d.A.obj x

def rawY : d.Raw → d.Y
  | .inl x => d.F.obj x
  | .inr (false, ⟨_, y, _⟩) => y
  | .inr (true, ⟨_, y, _⟩) => d.B.obj y

def rawIso : ∀ z : d.Raw, d.F.obj (d.baseX z) ≅ d.rawY z
  | .inl x => Iso.refl (d.F.obj x)
  | .inr (false, ⟨_, _, φ⟩) => φ
  | .inr (true, ⟨x, _, φ⟩) => eqToIso (congr_obj d.comm x) ≪≫ d.B.mapIso φ

def turn : d.Raw → d.Raw :=
  Sum.map d.A.obj (fun z ↦ (!z.1, z.2))

theorem baseX_turn (z : d.Raw) : d.baseX (d.turn z) = d.A.obj (d.baseX z) := by
  rcases z with x | ⟨(_ | _), ⟨x, _, _⟩⟩
  · rfl
  · rfl
  · exact (congr_obj d.aa x).symm

theorem rawY_turn (z : d.Raw) : d.rawY (d.turn z) = d.B.obj (d.rawY z) := by
  rcases z with x | ⟨(_ | _), ⟨_, y, _⟩⟩
  · exact congr_obj d.comm x
  · rfl
  · exact (congr_obj d.bb y).symm

def middle : Middle.{u} :=
  ⟨d.Raw, d.X, d.p ∘ d.baseX, d.p⟩

def rotation : Square d.middle d.middle where
  raw := d.turn
  center := d.A.obj
  colors := id
  raw_eq z := (congrArg d.p (d.baseX_turn z)).trans (d.fixed _)
  center_eq := d.fixed

theorem rotation_sq : comp d.rotation d.rotation = identity d.middle := by
  refine Square.ext (funext ?_) (funext (congr_obj d.aa)) rfl
  rintro (x | ⟨(_ | _), _⟩)
  · exact congrArg Sum.inl (congr_obj d.aa x)
  · rfl
  · rfl

abbrev Z : Type u :=
  Obj R Bool d.middle

def rotate : d.Z R ⥤ d.Z R :=
  paddedMap d.rotation Bool.not

theorem rotate_sq : d.rotate R ⋙ d.rotate R = 𝟭 _ :=
  CategoryTheory.Functor.ext (generator_sq d.rotation_sq) (fun _ _ _ ↦ Subsingleton.elim _ _)

theorem in_chunk {large : Bool} (gap : Gap R d.middle (!large) large) :
    Function.Surjective (color (R := R) (D := d.middle) (G := Bool)) ∧
    Unequal (color (R := R) (D := d.middle) (G := Bool)) := by
  have hp : Function.Surjective d.middle.p := fun c ↦
    let ⟨x, hx⟩ := d.surj c; ⟨.inl x, hx⟩
  obtain ⟨z, hz⟩ := hp large
  exact ⟨color_surjective hp, padded_unequal gap false z hz⟩

def incl : d.X ⥤ d.Z R where
  obj x := Obj.old (.inl x)
  map {x₁ x₂} a := ⟨⟨(d.hc x₁ x₂).mp ⟨a⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def retract : d.Z R ⥤ d.X where
  obj w := d.baseX (original w)
  map {w₁ w₂} a := Classical.choice ((d.hc _ _).mpr (show PaddedHom w₁ w₂ from a).down.down)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem incl_retract : d.incl R ⋙ d.retract R = 𝟭 d.X :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

theorem incl_injective : Function.Injective (d.incl R).obj :=
  fun _ _ h ↦ Sum.inl.inj (congrArg original h)

theorem incl_equivariant : d.A ⋙ d.incl R = d.incl R ⋙ d.rotate R :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

theorem retract_equivariant : d.rotate R ⋙ d.retract R = d.retract R ⋙ d.A :=
  CategoryTheory.Functor.ext
    (fun w ↦ (congrArg d.baseX (original_map _ _ w)).trans (d.baseX_turn _))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Canonical isomorphism in the padded middle from the included original to any object. -/
def baseIso (w : d.Z R) : (d.incl R).obj ((d.retract R).obj w) ≅ w :=
  paddedIso ⟨⟨rfl⟩⟩

/-- Explicit categorical equivalence witnessing that the left leg is a folk weak equivalence. -/
def equivalence : d.X ≌ d.Z R where
  functor := d.incl R
  inverse := d.retract R
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun w ↦ d.baseIso R w) (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

def inclFF : (d.incl R).FullyFaithful :=
  (d.equivalence R).fullyFaithfulFunctor

def proj : d.Z R ⥤ d.Y where
  obj w := d.rawY (original w)
  map {w₁ w₂} a :=
    (d.rawIso (original w₁)).inv ≫ d.F.map ((d.retract R).map a) ≫ (d.rawIso (original w₂)).hom
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem proj_equivariant : d.rotate R ⋙ d.proj R = d.proj R ⋙ d.B :=
  CategoryTheory.Functor.ext
    (fun w ↦ (congrArg d.rawY (original_map _ _ w)).trans (d.rawY_turn _))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

theorem proj_isofibration : IsIsofibration (d.proj R) := by
  intro w y e
  let x := d.baseX (original w)
  let φ : d.F.obj x ≅ y := d.rawIso (original w) ≪≫ e
  let w' : d.Z R := Obj.old (.inr (false, ⟨x, y, φ⟩))
  let θ : w ≅ w' := paddedIso ⟨⟨rfl⟩⟩
  exact ⟨w', rfl, θ, Iso.ext (Subsingleton.elim _ _)⟩

theorem factorization :
    d.incl R ⋙ d.proj R = d.F ∧
    Function.Injective (d.incl R).obj ∧
    Nonempty ((d.incl R).IsEquivalence) ∧
    IsIsofibration (d.proj R) :=
  ⟨CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _),
    d.incl_injective R, ⟨(d.equivalence R).isEquivalence_functor⟩, d.proj_isofibration R⟩

/-- Projective trivial-cofibration lifting for the actual padded outgoing left leg against any
equivariant isofibration `Q : K ⥤ L`. Neither `K` nor `L` is assumed thin. -/
theorem projective_lift {K : Type u₁} {L : Type u₂} [Category.{v₁} K] [Category.{v₂} L]
    (C : K ⥤ K) (cc : C ⋙ C = 𝟭 K) (M : L ⥤ L)
    (Q : K ⥤ L) (hQ : IsIsofibration Q) (eq : C ⋙ Q = Q ⋙ M)
    (U : d.X ⥤ K) (V : d.Z R ⥤ L)
    (hu : d.A ⋙ U = U ⋙ C) (hv : d.rotate R ⋙ V = V ⋙ M)
    (sq : U ⋙ Q = d.incl R ⋙ V) :
    ∃ T : d.Z R ⥤ K, d.incl R ⋙ T = U ∧ T ⋙ Q = V ∧ d.rotate R ⋙ T = T ⋙ C := by
  let Bundle := Σ (a b : K), a ≅ b
  let actK : Bundle → Bundle := fun t ↦ ⟨C.obj t.1, C.obj t.2.1, C.mapIso t.2.2⟩
  have inv : ∀ t : Bundle, actK (actK t) = t := by
    intro t
    change (⟨(C ⋙ C).obj t.1, (C ⋙ C).obj t.2.1, (C ⋙ C).mapIso t.2.2⟩ : Bundle) = t
    rw [cc]
    rcases t with ⟨a, b, ⟨hom, inv, hi, ih⟩⟩
    rfl
  let allowed (w : d.Z R) (t : Bundle) : Prop :=
    ∃ (ha : t.1 = U.obj ((d.retract R).obj w)) (hb : Q.obj t.2.1 = V.obj w),
      eqToIso (congrArg Q.obj ha) ≪≫ eqToIso (congr_obj sq ((d.retract R).obj w)) ≪≫
        V.mapIso (d.baseIso R w) = Q.mapIso t.2.2 ≪≫ eqToIso hb
  have avail : ∀ w : d.Z R, ∃ t : Bundle, allowed w t := by
    intro w
    let a := U.obj ((d.retract R).obj w)
    let ψ : Q.obj a ≅ V.obj w :=
      eqToIso (congr_obj sq ((d.retract R).obj w)) ≪≫ V.mapIso (d.baseIso R w)
    obtain ⟨b, hb, φ, hφ⟩ := hQ ψ
    refine ⟨⟨a, b, φ⟩, rfl, hb, Iso.ext ?_⟩
    have hφ' := congrArg Iso.hom hφ
    simpa [ψ] using hφ'.symm
  have stable : ∀ w t, allowed w t → allowed (generator d.rotation w) (actK t) := by
    rintro w ⟨a, b, φ⟩ ⟨ha, hb, h⟩
    dsimp only at ha hb h
    subst ha
    let w' : d.Z R := (d.rotate R).obj w
    change allowed w' ⟨C.obj (U.obj ((d.retract R).obj w)), C.obj b, C.mapIso φ⟩
    have ha' : C.obj (U.obj ((d.retract R).obj w)) = U.obj ((d.retract R).obj w') :=
      (congr_obj hu ((d.retract R).obj w)).symm.trans
        (congrArg U.obj (congr_obj (d.retract_equivariant R) w).symm)
    have hb' : Q.obj (C.obj b) = V.obj w' :=
      (congr_obj eq b).trans ((congrArg M.obj hb).trans (congr_obj hv w).symm)
    refine ⟨ha', hb', Iso.ext ?_⟩
    have hhom : Q.map φ.hom ≫ eqToHom hb =
        eqToHom (congr_obj sq ((d.retract R).obj w)) ≫ V.map (d.baseIso R w).hom := by
      have e := (congrArg Iso.hom h).symm
      simpa using e
    have hCQ := CategoryTheory.Functor.congr_hom eq φ.hom
    have hV := CategoryTheory.Functor.congr_hom hv (d.baseIso R w).hom
    have hZ : (d.rotate R).map (d.baseIso R w).hom =
        eqToHom ((congr_obj (d.incl_equivariant R) ((d.retract R).obj w)).symm.trans
          (congrArg (d.incl R).obj (congr_obj (d.retract_equivariant R) w).symm)) ≫
          (d.baseIso R w').hom := Subsingleton.elim _ _
    simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
    have step1 : Q.map (C.map φ.hom) ≫ eqToHom hb' =
        eqToHom (congr_obj eq (U.obj ((d.retract R).obj w))) ≫
          (M.map (Q.map φ.hom) ≫ M.map (eqToHom hb)) ≫ eqToHom (congr_obj hv w).symm := by
      change (C ⋙ Q).map φ.hom ≫ eqToHom hb' = _
      rw [hCQ]
      simp [eqToHom_map]
    rw [step1, ← Functor.map_comp, hhom, Functor.map_comp]
    have hV' : M.map (V.map (d.baseIso R w).hom) ≫ eqToHom (congr_obj hv w).symm =
        eqToHom (congr_obj hv ((d.incl R).obj ((d.retract R).obj w))).symm ≫
          V.map ((d.rotate R).map (d.baseIso R w).hom) := by
      change (V ⋙ M).map (d.baseIso R w).hom ≫ eqToHom (congr_obj hv w).symm = _
      have t := eqToHom (congr_obj hv ((d.incl R).obj ((d.retract R).obj w))).symm ≫= hV
      simpa [Category.assoc] using t.symm
    rw [Category.assoc (M.map _), hV', hZ, Functor.map_comp]
    simp [eqToHom_map]
  let pickRaw (p : d.Path) : Bundle := Classical.choose (avail (Obj.old (.inr (false, p))))
  let base : d.Raw → Bundle
    | .inl x => ⟨U.obj x, U.obj x, Iso.refl (U.obj x)⟩
    | .inr (false, p) => pickRaw p
    | .inr (true, p) => actK (pickRaw p)
  have comm : ∀ z : d.Raw, base (d.turn z) = actK (base z) := by
    rintro (x | ⟨(_ | _), p⟩)
    · have hrefl : actK ⟨U.obj x, U.obj x, Iso.refl (U.obj x)⟩ =
          ⟨C.obj (U.obj x), C.obj (U.obj x), Iso.refl (C.obj (U.obj x))⟩ := by
        dsimp [actK]
        congr 2
        exact Iso.ext (C.map_id (U.obj x))
      exact (congrArg (fun k : K ↦ (⟨k, k, Iso.refl k⟩ : Bundle)) (congr_obj hu x)).trans
        hrefl.symm
    · rfl
    · exact (inv _).symm
  have ok : ∀ z : d.Raw, allowed (Obj.old z) (base z) := by
    rintro (x | ⟨(_ | _), p⟩)
    · change allowed ((d.incl R).obj x) ⟨U.obj x, U.obj x, Iso.refl (U.obj x)⟩
      refine ⟨rfl, congr_obj sq x, Iso.ext ?_⟩
      have h0 : (d.baseIso R ((d.incl R).obj x)).hom = 𝟙 ((d.incl R).obj x) :=
        Subsingleton.elim _ _
      simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Iso.refl_hom, Q.map_id,
        Category.id_comp]
      erw [h0, V.map_id, Category.comp_id]
      exact eqToHom_trans _ _
    · exact Classical.choose_spec (avail (Obj.old (.inr (false, p))))
    · exact stable (Obj.old (.inr (false, p))) (pickRaw p)
        (Classical.choose_spec (avail (Obj.old (.inr (false, p)))))
  obtain ⟨lift, hOld, hAllowed, hEquiv⟩ :=
    extend_choices_univ d.rotation_sq actK inv allowed stable base comm ok avail
  let ha (w : d.Z R) : (lift w).1 = U.obj ((d.retract R).obj w) := (hAllowed w).choose
  let hb (w : d.Z R) : Q.obj (lift w).2.1 = V.obj w := (hAllowed w).choose_spec.choose
  have hIso (w : d.Z R) :
      eqToIso (congrArg Q.obj (ha w)) ≪≫ eqToIso (congr_obj sq ((d.retract R).obj w)) ≪≫
        V.mapIso (d.baseIso R w) = Q.mapIso (lift w).2.2 ≪≫ eqToIso (hb w) :=
    (hAllowed w).choose_spec.choose_spec
  let θ (w : d.Z R) : U.obj ((d.retract R).obj w) ≅ (lift w).2.1 :=
    eqToIso (ha w).symm ≪≫ (lift w).2.2
  let T : d.Z R ⥤ K :=
    { obj w := (lift w).2.1
      map {w₁ w₂} f := (θ w₁).inv ≫ U.map ((d.retract R).map f) ≫ (θ w₂).hom
      map_id w := by simp
      map_comp f g := by simp }
  refine ⟨T, ?_, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun x ↦ congrArg (fun t : Bundle ↦ t.2.1) (hOld (.inl x)))
      (fun x₁ x₂ f ↦ ?_)
    have hθ_hom (x : d.X) :
        (θ ((d.incl R).obj x)).hom =
          eqToHom (congrArg (fun t : Bundle ↦ t.2.1) (hOld (.inl x))).symm := by
      have aux : ∀ (t : Bundle) (ht : t = base (.inl x)) (hx : t.1 = U.obj x),
          (eqToIso hx.symm ≪≫ t.2.2).hom =
            eqToHom (congrArg (fun s : Bundle ↦ s.2.1) ht).symm := by
        intro t ht hx
        subst ht
        simp [base]
      exact aux (lift ((d.incl R).obj x)) (hOld (.inl x)) (ha ((d.incl R).obj x))
    have hθ_inv (x : d.X) :
        (θ ((d.incl R).obj x)).inv =
          eqToHom (congrArg (fun t : Bundle ↦ t.2.1) (hOld (.inl x))) := by
      have aux : ∀ (t : Bundle) (ht : t = base (.inl x)) (hx : t.1 = U.obj x),
          (eqToIso hx.symm ≪≫ t.2.2).inv =
            eqToHom (congrArg (fun s : Bundle ↦ s.2.1) ht) := by
        intro t ht hx
        subst ht
        simp [base]
      exact aux (lift ((d.incl R).obj x)) (hOld (.inl x)) (ha ((d.incl R).obj x))
    have hr : (d.retract R).map ((d.incl R).map f) = f := Subsingleton.elim _ _
    change (θ ((d.incl R).obj x₁)).inv ≫ U.map ((d.retract R).map ((d.incl R).map f)) ≫
      (θ ((d.incl R).obj x₂)).hom = _
    rw [hθ_inv x₁, hθ_hom x₂, hr]
    rfl
  · refine CategoryTheory.Functor.ext hb (fun w₁ w₂ f ↦ ?_)
    have hQθ_hom (w : d.Z R) :
        Q.map (θ w).hom =
          eqToHom (congr_obj sq ((d.retract R).obj w)) ≫ V.map (d.baseIso R w).hom ≫
            eqToHom (hb w).symm := by
      have e := congrArg Iso.hom (hIso w)
      dsimp [θ]
      rw [Functor.map_comp, eqToHom_map]
      have e' : Q.map (lift w).2.2.hom =
          eqToHom (congrArg Q.obj (ha w)) ≫ eqToHom (congr_obj sq ((d.retract R).obj w)) ≫
            V.map (d.baseIso R w).hom ≫ eqToHom (hb w).symm := by
        simpa [Category.assoc] using (e =≫ eqToHom (hb w).symm).symm
      rw [e']
      simp
    have hQθ_inv (w : d.Z R) :
        Q.map (θ w).inv =
          eqToHom (hb w) ≫ V.map (d.baseIso R w).inv ≫
            eqToHom (congr_obj sq ((d.retract R).obj w)).symm := by
      have e := congrArg Iso.inv (hIso w)
      dsimp [θ]
      rw [Functor.map_comp, eqToHom_map]
      have e' : Q.map (lift w).2.2.inv =
          eqToHom (hb w) ≫ V.map (d.baseIso R w).inv ≫
            eqToHom (congr_obj sq ((d.retract R).obj w)).symm ≫
            eqToHom (congrArg Q.obj (ha w)).symm := by
        simpa [Category.assoc] using (eqToHom (hb w) ≫= e).symm
      rw [e']
      simp
    have hsq : Q.map (U.map ((d.retract R).map f)) =
        eqToHom (congr_obj sq ((d.retract R).obj w₁)) ≫
          V.map ((d.incl R).map ((d.retract R).map f)) ≫
          eqToHom (congr_obj sq ((d.retract R).obj w₂)).symm :=
      CategoryTheory.Functor.congr_hom sq ((d.retract R).map f)
    have hZ : (d.baseIso R w₁).inv ≫ (d.incl R).map ((d.retract R).map f) ≫
        (d.baseIso R w₂).hom = f := Subsingleton.elim _ _
    change Q.map ((θ w₁).inv ≫ U.map ((d.retract R).map f) ≫ (θ w₂).hom) = _
    rw [Functor.map_comp, Functor.map_comp, hQθ_inv w₁, hQθ_hom w₂, hsq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    conv_rhs => rw [← hZ]
    simp only [Functor.map_comp, Category.assoc]
  · have hObj (w : d.Z R) : T.obj ((d.rotate R).obj w) = C.obj (T.obj w) :=
      congrArg (fun t : Bundle ↦ t.2.1) (hEquiv w)
    refine CategoryTheory.Functor.ext hObj (fun w₁ w₂ f ↦ ?_)
    have iso_hom (w : d.Z R) :
        (θ ((d.rotate R).obj w)).hom =
          eqToHom ((congrArg U.obj (congr_obj (d.retract_equivariant R) w)).trans
            (congr_obj hu ((d.retract R).obj w))) ≫
            C.map (θ w).hom ≫ eqToHom (hObj w).symm := by
      have aux : ∀ (t' t : Bundle) (ht : t' = actK t) {U₁ U₀ : K}
          (ha' : t'.1 = U₁) (ha₀ : t.1 = U₀) (hU : U₁ = C.obj U₀),
          (eqToIso ha'.symm ≪≫ t'.2.2).hom =
            eqToHom hU ≫ C.map (eqToIso ha₀.symm ≪≫ t.2.2).hom ≫
              eqToHom (congrArg (fun s : Bundle ↦ s.2.1) ht).symm := by
        intro t' t ht U₁ U₀ ha' ha₀ hU
        subst ht ha₀ hU
        simp [actK]
      exact aux (lift ((d.rotate R).obj w)) (lift w) (hEquiv w)
        (ha ((d.rotate R).obj w)) (ha w)
        ((congrArg U.obj (congr_obj (d.retract_equivariant R) w)).trans
          (congr_obj hu ((d.retract R).obj w)))
    have iso_inv (w : d.Z R) :
        (θ ((d.rotate R).obj w)).inv =
          eqToHom (hObj w) ≫ C.map (θ w).inv ≫
            eqToHom ((congrArg U.obj (congr_obj (d.retract_equivariant R) w)).trans
              (congr_obj hu ((d.retract R).obj w))).symm := by
      have aux : ∀ (t' t : Bundle) (ht : t' = actK t) {U₁ U₀ : K}
          (ha' : t'.1 = U₁) (ha₀ : t.1 = U₀) (hU : U₁ = C.obj U₀),
          (eqToIso ha'.symm ≪≫ t'.2.2).inv =
            eqToHom (congrArg (fun s : Bundle ↦ s.2.1) ht) ≫
              C.map (eqToIso ha₀.symm ≪≫ t.2.2).inv ≫ eqToHom hU.symm := by
        intro t' t ht U₁ U₀ ha' ha₀ hU
        subst ht ha₀ hU
        simp [actK]
      exact aux (lift ((d.rotate R).obj w)) (lift w) (hEquiv w)
        (ha ((d.rotate R).obj w)) (ha w)
        ((congrArg U.obj (congr_obj (d.retract_equivariant R) w)).trans
          (congr_obj hu ((d.retract R).obj w)))
    have hret : (d.retract R).map ((d.rotate R).map f) =
        eqToHom (congr_obj (d.retract_equivariant R) w₁) ≫
          d.A.map ((d.retract R).map f) ≫
          eqToHom (congr_obj (d.retract_equivariant R) w₂).symm :=
      CategoryTheory.Functor.congr_hom (d.retract_equivariant R) f
    have hU : U.map (d.A.map ((d.retract R).map f)) =
        eqToHom (congr_obj hu ((d.retract R).obj w₁)) ≫
          C.map (U.map ((d.retract R).map f)) ≫
          eqToHom (congr_obj hu ((d.retract R).obj w₂)).symm :=
      CategoryTheory.Functor.congr_hom hu ((d.retract R).map f)
    change (θ ((d.rotate R).obj w₁)).inv ≫ U.map ((d.retract R).map ((d.rotate R).map f)) ≫
      (θ ((d.rotate R).obj w₂)).hom =
      eqToHom (hObj w₁) ≫ C.map ((θ w₁).inv ≫ U.map ((d.retract R).map f) ≫ (θ w₂).hom) ≫
        eqToHom (hObj w₂).symm
    rw [iso_inv w₁, iso_hom w₂, hret, Functor.map_comp, Functor.map_comp, hU]
    simp only [eqToHom_map, Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]

structure Maps where
  S : d.X ⥤ e.X
  T : d.Y ⥤ e.Y
  square : d.F ⋙ T = S ⋙ e.F
  source : d.A ⋙ S = S ⋙ e.A
  target : d.B ⋙ T = T ⋙ e.B

instance mapsGroupoid : Groupoid (Maps d e) where
  Hom s t := (s.S ≅ t.S) × (s.T ≅ t.T)
  id _ := (Iso.refl _, Iso.refl _)
  comp a b := (a.1 ≪≫ b.1, a.2 ≪≫ b.2)
  inv a := (a.1.symm, a.2.symm)
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

instance mapsThin : Quiver.IsThin (Maps d e) := fun s t ↦
  inferInstanceAs (Subsingleton ((s.S ≅ t.S) × (s.T ≅ t.T)))

def sources : Maps d e ⥤ Core (d.X ⥤ e.X) where
  obj s := ⟨s.S⟩
  map a := ⟨a.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def targets : Maps d e ⥤ Core (d.Y ⥤ e.Y) where
  obj s := ⟨s.T⟩
  map a := ⟨a.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Strict compatibility on the entire mapping groupoid of outgoing squares. -/
theorem output_constraints :
    targets d e ⋙ ((whiskeringLeft _ _ _).obj d.F).core =
      sources d e ⋙ ((whiskeringRight _ _ _).obj e.F).core ∧
    sources d e ⋙ ((whiskeringLeft _ _ _).obj d.A).core =
      sources d e ⋙ ((whiskeringRight _ _ _).obj e.A).core ∧
    targets d e ⋙ ((whiskeringLeft _ _ _).obj d.B).core =
      targets d e ⋙ ((whiskeringRight _ _ _).obj e.B).core :=
  ⟨Incoming.Input.core_ext (fun s ↦ s.square),
    Incoming.Input.core_ext (fun s ↦ s.source),
    Incoming.Input.core_ext (fun s ↦ s.target)⟩

variable {d e k}

def Maps.unit (d : Output.{u}) : Maps d d := ⟨𝟭 _, 𝟭 _, rfl, rfl, rfl⟩

def Maps.paste (s : Maps d e) (t : Maps e k) : Maps d k where
  S := s.S ⋙ t.S
  T := s.T ⋙ t.T
  square := (congrArg (· ⋙ t.T) s.square).trans (congrArg (s.S ⋙ ·) t.square)
  source := (congrArg (· ⋙ t.S) s.source).trans (congrArg (s.S ⋙ ·) t.source)
  target := (congrArg (· ⋙ t.T) s.target).trans (congrArg (s.T ⋙ ·) t.target)

def Maps.mapPath (s : Maps d e) (p : d.Path) : e.Path :=
  ⟨s.S.obj p.1, s.T.obj p.2.1, eqToIso (congr_obj s.square.symm p.1) ≪≫ s.T.mapIso p.2.2⟩

def Maps.changeRaw (s : Maps d e) : d.Raw → e.Raw :=
  Sum.map s.S.obj (fun z ↦ (z.1, s.mapPath z.2))

theorem Maps.baseX_changeRaw (s : Maps d e) (z : d.Raw) :
    e.baseX (s.changeRaw z) = s.S.obj (d.baseX z) := by
  rcases z with x | ⟨(_ | _), ⟨x, _, _⟩⟩
  · rfl
  · rfl
  · exact congr_obj s.source.symm x

theorem Maps.rawY_changeRaw (s : Maps d e) (z : d.Raw) :
    e.rawY (s.changeRaw z) = s.T.obj (d.rawY z) := by
  rcases z with x | ⟨(_ | _), ⟨x, y, _⟩⟩
  · exact (congr_obj s.square x).symm
  · rfl
  · exact (congr_obj s.target y).symm

theorem Maps.turn_changeRaw (s : Maps d e) (z : d.Raw) :
    s.changeRaw (d.turn z) = e.turn (s.changeRaw z) := by
  rcases z with x | ⟨_, _⟩
  · exact congrArg Sum.inl (congr_obj s.source x)
  · rfl

def Maps.colors (s : Maps d e) (c : Bool) : Bool :=
  e.p (s.S.obj (Classical.choose (d.surj c)))

theorem Maps.onColor (s : Maps d e) (x : d.X) :
    e.p (s.S.obj x) = s.colors (d.p x) := by
  obtain ⟨a⟩ := (d.hc x (Classical.choose (d.surj (d.p x)))).mpr
    (Classical.choose_spec (d.surj (d.p x))).symm
  exact (e.hc _ _).mp ⟨s.S.map a⟩

def Maps.induced (s : Maps d e) : Square d.middle e.middle where
  raw := s.changeRaw
  center := s.S.obj
  colors := s.colors
  raw_eq z := (congrArg e.p (s.baseX_changeRaw z)).trans (s.onColor _)
  center_eq := s.onColor

theorem Maps.induced_unit (d : Output.{u}) :
    (Maps.unit d).induced = identity d.middle := by
  refine Square.ext (funext ?_) rfl (funext fun c ↦ ?_)
  · rintro (x | ⟨g, ⟨x, y, φ⟩⟩)
    · rfl
    · exact congrArg (fun p : d.F.obj x ≅ y ↦ (Sum.inr (g, ⟨x, y, p⟩) : d.Raw))
        (Iso.ext (Subsingleton.elim _ _))
  · obtain ⟨x, rfl⟩ := d.surj c
    exact ((Maps.unit d).onColor x).symm

theorem Maps.induced_paste (s : Maps d e) (t : Maps e k) :
    comp s.induced t.induced = (s.paste t).induced := by
  refine Square.ext (funext ?_) rfl (funext fun c ↦ ?_)
  · rintro (x | ⟨g, ⟨x, y, φ⟩⟩)
    · rfl
    · exact congrArg
        (fun p : k.F.obj (t.S.obj (s.S.obj x)) ≅ t.T.obj (s.T.obj y) ↦
          (Sum.inr (g, ⟨t.S.obj (s.S.obj x), t.T.obj (s.T.obj y), p⟩) : k.Raw))
        (Iso.ext (Subsingleton.elim _ _))
  · obtain ⟨x, rfl⟩ := d.surj c
    exact ((t.onColor _).trans (congrArg t.colors (s.onColor x))).symm.trans
      ((s.paste t).onColor x)

theorem Maps.induced_equivariant (s : Maps d e) :
    comp d.rotation s.induced = comp s.induced e.rotation :=
  Square.ext (funext s.turn_changeRaw) (funext (congr_obj s.source)) rfl

def changeFunctor (s : Maps d e) : d.Z R ⥤ e.Z R :=
  paddedMap s.induced id

theorem change_unit (d : Output.{u}) : changeFunctor R (Maps.unit d) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun w ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change map (Maps.unit d).induced id w = w
  rw [Maps.induced_unit, map_id]

theorem change_comp (s : Maps d e) (t : Maps e k) :
    changeFunctor R s ⋙ changeFunctor R t = changeFunctor R (s.paste t) := by
  refine CategoryTheory.Functor.ext (fun w ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change map t.induced id (map s.induced id w) = map (s.paste t).induced id w
  rw [map_comp, Maps.induced_paste]
  rfl

theorem change_equivariant (s : Maps d e) :
    d.rotate R ⋙ changeFunctor R s = changeFunctor R s ⋙ e.rotate R :=
  CategoryTheory.Functor.ext (equivariant _ s.induced_equivariant)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

theorem change_legs (s : Maps d e) :
    d.incl R ⋙ changeFunctor R s = s.S ⋙ e.incl R ∧
    d.proj R ⋙ s.T = changeFunctor R s ⋙ e.proj R := by
  refine ⟨CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _),
    CategoryTheory.Functor.ext (fun w ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)⟩
  change s.T.obj (d.rawY (original w)) = e.rawY (original (map s.induced id w))
  rw [original_map]
  exact (s.rawY_changeRaw (original w)).symm

/-- Invertible transformations of outgoing squares lift from the source maps. -/
def changeIso {s t : Maps d e} (h : ∀ x : d.X, e.p (s.S.obj x) = e.p (t.S.obj x)) :
    changeFunctor R s ≅ changeFunctor R t :=
  NatIso.ofComponents
    (fun w ↦ paddedIso ⟨liftIso (f := s.induced) (g := t.induced)
      (fun z ↦ (congrArg e.p (s.baseX_changeRaw z)).trans
        ((h (d.baseX z)).trans (congrArg e.p (t.baseX_changeRaw z)).symm)) id id w⟩)
    (fun _ ↦ Subsingleton.elim _ _)

variable (d e k)

def pasting : Maps d e × Maps e k ⥤ Maps d k where
  obj p := p.1.paste p.2
  map a := (NatIso.hcomp a.1.1 a.2.1, NatIso.hcomp a.1.2 a.2.2)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def onCore : Maps d e ⥤ Core (d.Z R ⥤ e.Z R) where
  obj s := ⟨changeFunctor R s⟩
  map {s t} a := ⟨changeIso R (s := s) (t := t) (fun x ↦ (e.hc _ _).mp ⟨a.1.hom.app x⟩)⟩
  map_id _ := Core.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := Core.hom_ext (Subsingleton.elim _ _)

theorem onCore_unit : (onCore d d R).obj (Maps.unit d) = ⟨𝟭 _⟩ :=
  congrArg Core.mk (change_unit R d)

def horizontal : Core (d.Z R ⥤ e.Z R) × Core (e.Z R ⥤ k.Z R) ⥤ Core (d.Z R ⥤ k.Z R) where
  obj p := ⟨p.1.of ⋙ p.2.of⟩
  map a := ⟨NatIso.hcomp a.1.iso a.2.iso⟩
  map_id _ := Core.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := Core.hom_ext (Subsingleton.elim _ _)

theorem onCore_comp :
    ((onCore d e R).prod (onCore e k R)) ⋙ horizontal d e k R =
      pasting d e k ⋙ onCore d k R :=
  Incoming.Input.core_ext (fun ⟨s, t⟩ ↦ change_comp R s t)

theorem onCore_equivariant :
    onCore d e R ⋙ ((whiskeringLeft _ _ _).obj (d.rotate R)).core =
      onCore d e R ⋙ ((whiskeringRight _ _ _).obj (e.rotate R)).core :=
  Incoming.Input.core_ext (fun s ↦ change_equivariant R s)

theorem onCore_legs :
    onCore d e R ⋙ ((whiskeringLeft _ _ _).obj (d.incl R)).core =
      sources d e ⋙ ((whiskeringRight _ _ _).obj (e.incl R)).core ∧
    targets d e ⋙ ((whiskeringLeft _ _ _).obj (d.proj R)).core =
      onCore d e R ⋙ ((whiskeringRight _ _ _).obj (e.proj R)).core :=
  ⟨Incoming.Input.core_ext (fun s ↦ (change_legs R s).1),
    Incoming.Input.core_ext (fun s ↦ (change_legs R s).2)⟩

def onNerve : nerve (Maps d e) ⟶ nerve (Core (d.Z R ⥤ e.Z R)) :=
  nerveMap (onCore d e R)

theorem onNerve_unit (n : SimplexCategoryᵒᵖ) :
    (onNerve d d R).app n ((CategoryTheory.Functor.const _).obj (Maps.unit d)) =
      (CategoryTheory.Functor.const _).obj ⟨𝟭 _⟩ := by
  rw [← onCore_unit d R]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ Core.hom_ext (Subsingleton.elim _ _))

theorem onNerve_comp (n : SimplexCategoryᵒᵖ) (x : (nerve (Maps d e)).obj n)
    (y : (nerve (Maps e k)).obj n) :
    (nerveMap (horizontal d e k R)).app n
        (((onNerve d e R).app n x).prod' ((onNerve e k R).app n y)) =
      (onNerve d k R).app n ((nerveMap (pasting d e k)).app n (x.prod' y)) :=
  congrArg (fun F ↦ (nerveMap F).app n (x.prod' y)) (onCore_comp d e k R)

theorem onNerve_equivariant :
    onNerve d e R ≫ nerveMap ((whiskeringLeft _ _ _).obj (d.rotate R)).core =
      onNerve d e R ≫ nerveMap ((whiskeringRight _ _ _).obj (e.rotate R)).core :=
  congrArg nerveMap (onCore_equivariant d e R)

theorem onNerve_legs :
    onNerve d e R ≫ nerveMap ((whiskeringLeft _ _ _).obj (d.incl R)).core =
      nerveMap (sources d e) ≫ nerveMap ((whiskeringRight _ _ _).obj (e.incl R)).core ∧
    nerveMap (targets d e) ≫ nerveMap ((whiskeringLeft _ _ _).obj (d.proj R)).core =
      onNerve d e R ≫ nerveMap ((whiskeringRight _ _ _).obj (e.proj R)).core :=
  ⟨congrArg nerveMap (onCore_legs d e R).1, congrArg nerveMap (onCore_legs d e R).2⟩

section FiniteEnumeration

open W

/-- Dependent flatMap enumeration preserving `Nodup` for finite `Sigma` types. -/
theorem nodup_sigma {α : Type} {β : α → Type} :
    ∀ {xs : List α} (_ : xs.Nodup) (ys : ∀ a, List (β a)) (_ : ∀ a, (ys a).Nodup),
      (xs.flatMap fun a ↦ (ys a).map (Sigma.mk a)).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: rest, hcons, ys, hy => by
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hcons
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨(hy a).map (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2),
      nodup_sigma hrest ys hy, fun _ hz₁ _ hz₂ heq ↦ ?_⟩
    subst heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz₁
    obtain ⟨a', ha', hz'⟩ := List.mem_flatMap.mp hz₂
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hz'
    cases heq
    exact ha ha'

def enumIso {Y : Type} [SmallCategory Y] (y₁ y₂ : Y) : List (y₁ ≅ y₂) :=
  open Classical in
  if h : Nonempty (y₁ ≅ y₂) then [Classical.choice h] else []

theorem nodup_enumIso {Y : Type} [SmallCategory Y] (y₁ y₂ : Y) :
    (enumIso y₁ y₂).Nodup := by
  unfold enumIso
  split <;> simp

theorem mem_enumIso {Y : Type} [SmallCategory Y] [Quiver.IsThin Y]
    {y₁ y₂ : Y} (φ : y₁ ≅ y₂) : φ ∈ enumIso y₁ y₂ := by
  unfold enumIso
  rw [dite_eq_left ⟨φ⟩]
  exact List.mem_singleton.mpr (Iso.ext (Subsingleton.elim _ _))

/-- Finite arity gap for any outgoing arrow out of `W` into an enumerated thin category `Y`. -/
def wOutputGap {Y : Type} [SmallCategory Y] [Quiver.IsThin Y]
    (F : W ⥤ Y) (A : W ⥤ W) (B : Y ⥤ Y) (aa : A ⋙ A = 𝟭 W) (bb : B ⋙ B = 𝟭 Y)
    (comm : A ⋙ F = F ⋙ B) (ys : List Y) (hy : ys.Nodup) (hcy : ∀ y, y ∈ ys) :
    Gap finiteArities
      (Output.mk W Y F A B aa bb comm component
        (fun b ↦ ⟨rep b, component_rep b⟩) Incoming.moving_homs UnequalComponents.unequal).middle
      false true := by
  let d := Output.mk W Y F A B aa bb comm component
    (fun b ↦ ⟨rep b, component_rep b⟩) Incoming.moving_homs UnequalComponents.unequal
  let ws : List W := [single, pair false, pair true]
  have hws : ws.Nodup := by simp [ws, List.nodup_cons]
  have hcws : ∀ x : W, x ∈ ws := by rintro (_ | (_ | _)) <;> simp [ws]
  let paths : List d.Path :=
    ws.flatMap fun x ↦ (ys.flatMap fun y ↦ (enumIso (F.obj x) y).map (Sigma.mk y)).map (Sigma.mk x)
  have hpaths : paths.Nodup :=
    nodup_sigma hws _ (fun x ↦ nodup_sigma hy _ (fun y ↦ nodup_enumIso (F.obj x) y))
  have hcpaths : ∀ p : d.Path, p ∈ paths := by
    rintro ⟨x, y, φ⟩
    exact List.mem_flatMap.mpr ⟨x, hcws x, List.mem_map.mpr
      ⟨⟨y, φ⟩, List.mem_flatMap.mpr ⟨y, hcy y, List.mem_map.mpr ⟨φ, mem_enumIso φ, rfl⟩⟩, rfl⟩⟩
  let boolPaths : List (Bool × d.Path) :=
    paths.map (Prod.mk false) ++ paths.map (Prod.mk true)
  have hbp : boolPaths.Nodup := by
    refine List.nodup_append.mpr ⟨hpaths.map (fun _ _ h ↦ (Prod.mk.inj h).2),
      hpaths.map (fun _ _ h ↦ (Prod.mk.inj h).2), fun _ hz₁ _ hz₂ heq ↦ ?_⟩
    subst heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz₁
    obtain ⟨_, _, h⟩ := List.mem_map.mp hz₂
    cases h
  have hcbp : ∀ z : Bool × d.Path, z ∈ boolPaths := by
    rintro ⟨(_ | _), p⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hcpaths p, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hcpaths p, rfl⟩)
  let raws : List d.Raw := ws.map Sum.inl ++ boolPaths.map Sum.inr
  have hraws : raws.Nodup := by
    refine List.nodup_append.mpr ⟨hws.map Sum.inl_injective, hbp.map Sum.inr_injective,
      fun _ hz₁ _ hz₂ heq ↦ ?_⟩
    subst heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz₁
    obtain ⟨_, _, h⟩ := List.mem_map.mp hz₂
    cases h
  have hcraws : ∀ z : d.Raw, z ∈ raws := by
    rintro (x | bp)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hcws x, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨bp, hcbp bp, rfl⟩)
  let all : List (d.middle.Z ⊕ d.middle.T) := raws.map Sum.inl ++ ws.map Sum.inr
  have hall : all.Nodup := by
    refine List.nodup_append.mpr ⟨hraws.map Sum.inl_injective, hws.map Sum.inr_injective,
      fun _ hz₁ _ hz₂ heq ↦ ?_⟩
    subst heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz₁
    obtain ⟨_, _, h⟩ := List.mem_map.mp hz₂
    cases h
  have hcall : ∀ z : d.middle.Z ⊕ d.middle.T, z ∈ all := by
    rintro (z | x)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨z, hcraws z, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨x, hcws x, rfl⟩)
  have hbig : ([pair false, pair true] : List d.middle.T).Nodup := by
    change ([pair false, pair true] : List W).Nodup
    simp [List.nodup_cons]
  refine finiteGap true all hall hcall [pair false, pair true] [single]
    hbig ?_ ?_ (Nat.lt_succ_self 1)
  · intro (x : W) hx
    cases x with
    | single => cases hx with | tail _ h => cases h with | tail _ k => cases k
    | pair => rfl
  · rintro (_ | _) h
    · exact List.mem_cons_self
    · cases h

end FiniteEnumeration

section Moving

open W Opposite
open scoped Simplicial

def movingOutput : Output :=
  Output.mk W W moving moving moving moving_sq moving_sq rfl component
    (fun b ↦ ⟨rep b, component_rep b⟩) Incoming.moving_homs UnequalComponents.unequal

def movingOutputGap : Gap finiteArities movingOutput.middle false true :=
  wOutputGap moving moving moving moving_sq moving_sq rfl
    [single, pair false, pair true] (by simp [List.nodup_cons])
    (by rintro (_ | (_ | _)) <;> simp)

def movingCopy : movingOutput.Z finiteArities :=
  (realize movingOutputGap false (.inl (pair false)) rfl (blank _ _ _)).val

def movingSquare : Maps movingOutput movingOutput := ⟨moving, moving, rfl, rfl, rfl⟩

def movingEdge : movingSquare ⟶ Maps.unit movingOutput :=
  let i : moving ≅ 𝟭 W := comparison (fun x ↦ ⟨component_move x⟩)
  (i, i)

/-- Evaluating the nerve edge at a padded copy over `pair false` and projecting to `W`
separates the two endpoints (`pair false` vs `pair true`). -/
example :
    let edge := (onNerve movingOutput movingOutput finiteArities).app (op ⦋1⦌)
      (ComposableArrows.mk₁ movingEdge)
    let eval (f : Core (movingOutput.Z finiteArities ⥤ movingOutput.Z finiteArities)) :=
      (movingOutput.proj finiteArities).obj (f.of.obj movingCopy)
    eval edge.left = pair false ∧ eval edge.right = pair true := by
  intro edge eval
  have h1 := congr_obj (change_legs finiteArities movingSquare).2 movingCopy
  have h2 := congr_obj (change_legs finiteArities (Maps.unit movingOutput)).2 movingCopy
  exact ⟨h1.symm, h2.symm⟩

/-- Lifting against the outgoing isofibration `proj` produces an equivariant endofunctor
of the padded middle that moves a padded copy. -/
example :
    let Z := movingOutput.Z finiteArities
    ∃ T : Z ⥤ Z,
      movingOutput.incl finiteArities ⋙ T = movingOutput.incl finiteArities ∧
      movingOutput.rotate finiteArities ⋙ T = T ⋙ movingOutput.rotate finiteArities ∧
      T.obj ((movingOutput.rotate finiteArities).obj movingCopy) ≠ T.obj movingCopy := by
  intro Z
  let Q := movingOutput.proj finiteArities
  obtain ⟨hfac, _, _, hQ⟩ := movingOutput.factorization finiteArities
  have hrot := movingOutput.rotate_sq finiteArities
  have hincl := movingOutput.incl_equivariant finiteArities
  have hproj := movingOutput.proj_equivariant finiteArities
  obtain ⟨T, ht, hq, he⟩ := movingOutput.projective_lift finiteArities
    (movingOutput.rotate finiteArities) hrot moving Q hQ hproj
    (movingOutput.incl finiteArities) Q hincl hproj rfl
  refine ⟨T, ht, he, fun h ↦ ?_⟩
  have hq' (w) : Q.obj (T.obj w) = Q.obj w := congr_obj hq w
  have hz : Q.obj ((movingOutput.rotate finiteArities).obj movingCopy) = Q.obj movingCopy :=
    (hq' _).symm.trans ((congrArg Q.obj h).trans (hq' _))
  have hm := (congr_obj hproj movingCopy).symm.trans hz
  exact (show pair false ≠ pair true by intro k; cases k) hm

end Moving

end Output

end

end HigherToposTheory.Examples.UnequalComponents.Padding.Outgoing
