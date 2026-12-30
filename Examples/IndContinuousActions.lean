module

public import HigherToposTheory.Chapter7.IndContinuousActions

/-!
# Positive witnesses and sharpness controls for `IndContinuousActions` (HTT Remark 7.1.6.14)

We exercise `HigherToposTheory.IndContinuousActions` on concrete positive and negative controls
separating finite representables, Ind-representables (equivalently left-exact presheaves on
`SmallFinAct G`), finite-coproduct-preserving presheaves, empty-preserving presheaves, and
arbitrary presheaves:

1. `empty_presheaf_not_ind`: the constant `Empty` presheaf fails already at `emptyFinite G`
   (adapted from `@Yonoha` in
   [Hub #3834#issuecomment-7981055240](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3834#issuecomment-7981055240)).
2. `infinite_ind_not_representable`: the trivial `G`-action on `ℕ` is Ind-representable but not
   representable by any finite `G`-set (adapted from `@Yonoha` in
   [Hub #3834#issuecomment-7981055240](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3834#issuecomment-7981055240)).
3. `constColor_passes_empty_not_ind`: the constant-`Bool`-valued presheaf is singleton on
   `emptyFinite G`, yet fails to be Ind-representable by naturality along the two inclusions
   `Unit ⟶ Bool` (adapted from `@Yonoha` in
   [Hub #3834#issuecomment-7981239354](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3834#issuecomment-7981239354)).
4. `infiniteMoving_ind_and_leftExact`: for the finite discrete group `H = Equiv.Perm Bool` (`C₂`),
   the genuinely moving infinite action on `ℕ × Bool` (where the nontrivial swap moves every point)
   is Ind-representable, not finite-representable, and yields a `PreservesFiniteLimits` presheaf
   on `SmallFinAct H` via `smallProbes_essImage_iff_preservesFiniteLimits`.
5. `freePresheaf_coproducts_and_not_ind` & `smallFreePresheaf_not_preservesFiniteLimits`:
   for `H = Equiv.Perm Bool` (`C₂`), the presheaf `freePresheaf` (singleton on free finite
   `H`-sets, empty otherwise) sends the empty action to a singleton and preserves binary
   coproducts (`freePresheaf(X ⊔ Y) ≃ freePresheaf(X) × freePresheaf(Y)`), yet fails to be
   Ind-representable and fails `PreservesFiniteLimits` on `SmallFinAct H` (isolating the
   coequalizer obstruction `H ⇉ H → *`; formalized following `@Yonoha` in
   [Hub #3834#issuecomment-8044349649](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3834#issuecomment-8044349649)).
-/

@[expose] public section

open CategoryTheory Limits

namespace HigherToposTheory.IndContinuousActions.Examples

open FiniteInvariantStages CompactContinuousProbes HigherToposTheory.IndContinuousActions

section GeneralCompactGroup

variable (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G]

/-- The trivial continuous discrete `G`-action on a type `T`. -/
def trivial (T : Type) : CAct G :=
  ⟨(Functor.const (SingleObj G)).obj T, by
    intro x
    change @Continuous G T _ ⊥ (fun _ : G => x)
    exact @continuous_const G T _ ⊥ x⟩

/-- The empty finite continuous discrete `G`-set. -/
def emptyFinite : FinAct G := ⟨trivial G Empty, (inferInstance : Finite Empty)⟩

/-- Any finite type with the trivial `G`-action as an object of `FinAct G`. -/
def finTriv (T : Type) [Finite T] : FinAct G := ⟨trivial G T, (inferInstance : Finite T)⟩

/-- The unique equivariant map from the empty `G`-set into any `X : CAct G`. -/
def emptyMap (X : CAct G) : trivial G Empty ⟶ X :=
  asHom _ (Y := X) (fun a : Empty => a.elim) (by intro _ x; exact x.elim)

/-- Not every presheaf is in the Ind essential image: all representable tests have a map from
the empty probe, and nonempty filtered colimits cannot remove that map. -/
theorem empty_presheaf_not_ind :
    ¬ filteredRepresentables G ((Functor.const (FinAct G)ᵒᵖ).obj Empty) := by
  intro h
  obtain ⟨X, ⟨e⟩⟩ := (essImage_iff _).mpr h
  exact (e.hom.app (Opposite.op (emptyFinite G)) (emptyMap G X)).elim

/-- The trivial action on `ℕ` is an Ind object after restricted Yoneda, yet not itself
representable by any finite `G`-set. -/
theorem infinite_ind_not_representable :
    filteredRepresentables G ((probes G).obj (trivial G ℕ)) ∧
    IsIndObject ((probes G).obj (trivial G ℕ)) ∧
    ¬ ∃ Z : FinAct G, Nonempty (yoneda.obj Z ≅ (probes G).obj (trivial G ℕ)) := by
  refine ⟨(essImage_iff _).mp ⟨_, ⟨Iso.refl _⟩⟩,
    (essImage_iff_isIndObject _).mp ⟨_, ⟨Iso.refl _⟩⟩, ?_⟩
  rintro ⟨Z, ⟨e⟩⟩
  let f := (fullyFaithful_probes (G := G)).preimageIso
    ((finiteYonedaComparison.app Z).symm ≪≫ e)
  let : Finite (Carrier Z.obj.obj) := Z.property
  let equiv := ((carrierFunctor (G := G)).mapIso f).toEquiv
  let : Finite ℕ := Finite.of_equiv (Carrier Z.obj.obj) equiv
  exact not_finite ℕ

/-- Constant `Bool`-valued functions on the carrier of a finite `G`-set. -/
def ConstColor (Z : FinAct G) := {f : Carrier Z.obj.obj → Bool // ∀ x y, f x = f y}

/-- The presheaf of constant `Bool`-valued functions on `FinAct G`. -/
def constColorPresheaf : PSh G where
  obj Z := ConstColor G Z.unop
  map t := ↾fun s => ⟨fun z => s.val (homFn _ t.unop.hom z), fun _ _ => s.property _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Constant coloring of `Z` by a chosen `b : Bool`. -/
def colorTag (Z : FinAct G) (b : Bool) : (constColorPresheaf G).obj (Opposite.op Z) :=
  ⟨fun _ => b, fun _ _ => rfl⟩

/-- `constColorPresheaf G` passes the empty-probe test: its value on `emptyFinite G` is a
singleton. -/
@[instance_reducible]
def constColor_empty_unique : Unique ((constColorPresheaf G).obj (Opposite.op (emptyFinite G))) where
  default := colorTag G _ false
  uniq _ := Subtype.ext (funext (fun (x : Empty) => x.elim))

/-- The two inclusions `Unit ⟶ Bool` as morphisms of trivial finite `G`-sets. -/
def boolInc (b : Bool) : finTriv G Unit ⟶ finTriv G Bool :=
  ObjectProperty.homMk (asHom _ (Y := trivial G Bool) (fun _ => b) (by intros; rfl))

/-- `constColorPresheaf G` passes the empty-probe test, yet fails to be Ind-representable because
naturality along the two inclusions `Unit ⟶ Bool` forces a single constant coloring of `Bool` to
take both values. -/
theorem constColor_passes_empty_not_ind :
    Nonempty (Unique ((constColorPresheaf G).obj (Opposite.op (emptyFinite G)))) ∧
    ¬ filteredRepresentables G (constColorPresheaf G) := by
  refine ⟨⟨constColor_empty_unique G⟩, fun h => ?_⟩
  obtain ⟨X, ⟨e⟩⟩ := (essImage_iff _).mpr h
  let U := finTriv G Unit
  let B := finTriv G Bool
  let v (b : Bool) : U.obj ⟶ X := e.inv.app (Opposite.op U) (colorTag G U b)
  let mix : B.obj ⟶ X := asHom _ (fun (b : Bool) => homFn _ (v b) ()) (by
    intro g b
    exact ((v b).hom.naturality_apply (X := SingleObj.star G) (Y := SingleObj.star G) g ()).symm)
  have split (b : Bool) : (boolInc G b).hom ≫ mix = v b := by
    apply homFn_inj
    funext u
    cases u
    rfl
  let s := e.hom.app (Opposite.op B) mix
  have color (b : Bool) : s.val b = b := by
    have nat := ConcreteCategory.congr_hom (e.hom.naturality (boolInc G b).op) mix
    change e.hom.app (Opposite.op U) ((boolInc G b).hom ≫ mix) =
      (constColorPresheaf G).map (boolInc G b).op s at nat
    rw [split] at nat
    have eu : e.hom.app (Opposite.op U) (v b) = colorTag G U b :=
      ConcreteCategory.congr_hom (e.inv_hom_id_app (Opposite.op U)) _
    exact congrArg (fun z : (constColorPresheaf G).obj (Opposite.op U) => z.val ())
      (nat.symm.trans eu)
  exact Bool.noConfusion ((color false).symm.trans ((s.property false true).trans (color true)))

end GeneralCompactGroup

section C2Controls

/-- The finite discrete group `C₂` realized as `Equiv.Perm Bool`. -/
abbrev C2 := Equiv.Perm Bool

local instance : TopologicalSpace C2 := ⊥
local instance : DiscreteTopology C2 := ⟨rfl⟩
local instance : Finite C2 :=
  Finite.of_injective (fun σ : C2 => (σ.toFun false, σ.toFun true)) (by
    intro σ τ h
    ext b
    cases b
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h)

/-- Helper packaging any `SingleObj C2 ⥤ Type` as a continuous discrete `C2`-set. -/
def packC2 (A : SingleObj C2 ⥤ Type) : CAct C2 :=
  ⟨A, by
    intro x
    let : TopologicalSpace (Carrier A) := ⊥
    exact continuous_of_discreteTopology⟩

/-- The nontrivial swap element of `C2`. -/
def swapC2 : C2 := Equiv.swap false true

theorem swapC2_ne_one : swapC2 ≠ (1 : C2) := by
  intro h
  have := congrArg (fun σ : C2 => σ false) h
  exact Bool.noConfusion this

/-- The free left-regular `C2`-action on `Bool`. -/
def regActionFunctor : SingleObj C2 ⥤ Type where
  obj _ := Bool
  map σ := ↾fun b : Bool => (show C2 from σ).toFun b
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The free left-regular `C2`-set as an object of `FinAct C2`. -/
def regFin : FinAct C2 := ⟨packC2 regActionFunctor, (inferInstance : Finite Bool)⟩

/-- The genuinely moving infinite `C2`-action on `ℕ × Bool` acting by permutation on `Bool`. -/
def infiniteMovingFunctor : SingleObj C2 ⥤ Type where
  obj _ := ℕ × Bool
  map σ := ↾fun p : ℕ × Bool => (p.1, (show C2 from σ).toFun p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The moving infinite continuous discrete `C2`-set `ℕ × Bool`. -/
def infiniteMoving : CAct C2 := packC2 infiniteMovingFunctor

/-- Positive moving witness: `infiniteMoving` has a genuinely nontrivial `C2`-action, is
Ind-representable on `FinAct C2`, is not representable by any finite `C2`-set, and its image
under `smallProbes C2` preserves all finite limits on `SmallFinAct C2`. -/
theorem infiniteMoving_ind_and_leftExact :
    act infiniteMoving.obj swapC2 (0, false) ≠ (0, false) ∧
    filteredRepresentables C2 ((probes C2).obj infiniteMoving) ∧
    PreservesFiniteLimits ((smallProbes C2).obj infiniteMoving) ∧
    ¬ ∃ Z : FinAct C2, Nonempty (yoneda.obj Z ≅ (probes C2).obj infiniteMoving) := by
  refine ⟨?_, (essImage_iff _).mp ⟨_, ⟨Iso.refl _⟩⟩,
    (smallProbes_essImage_iff_preservesFiniteLimits _).mp ⟨_, ⟨Iso.refl _⟩⟩, ?_⟩
  · intro h
    exact Bool.noConfusion (congrArg Prod.snd h)
  · rintro ⟨Z, ⟨e⟩⟩
    let f := (fullyFaithful_probes (G := C2)).preimageIso
      ((finiteYonedaComparison.app Z).symm ≪≫ e)
    let : Finite (Carrier Z.obj.obj) := Z.property
    let equiv := ((carrierFunctor (G := C2)).mapIso f).toEquiv
    let : Finite (ℕ × Bool) := Finite.of_equiv (Carrier Z.obj.obj) equiv
    let : Finite ℕ := Finite.of_injective (fun n : ℕ => (n, false)) (fun _ _ h => congrArg Prod.fst h)
    exact not_finite ℕ

/-- A finite `C2`-set is free if every point has trivial stabilizer. -/
def IsFreeFinAct (Z : FinAct C2) : Prop :=
  ∀ (σ : C2) (x : Carrier Z.obj.obj), act Z.obj.obj σ x = x → σ = 1

/-- Any equivariant map into a free finite `C2`-set forces the domain to be free. -/
theorem isFreeFinAct_of_hom {W Z : FinAct C2} (f : W ⟶ Z) (hZ : IsFreeFinAct Z) :
    IsFreeFinAct W := by
  intro σ x hx
  apply hZ σ (homFn _ f.hom x)
  have nat := (f.hom.hom.naturality_apply (X := SingleObj.star C2) (Y := SingleObj.star C2) σ x).symm
  exact nat.trans (congrArg (homFn _ f.hom) hx)

/-- The presheaf on `FinAct C2` that is singleton (`PLift True`) on free finite `C2`-sets and
empty (`PLift False`) on nonfree finite `C2`-sets. -/
def freePresheaf : PSh C2 where
  obj Z := PLift (IsFreeFinAct Z.unop)
  map f := ↾fun h => ⟨isFreeFinAct_of_hom f.unop h.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The disjoint union of two finite `C2`-sets as an object of `FinAct C2`. -/
def sumFinAct (X Y : FinAct C2) : FinAct C2 :=
  ⟨packC2
    { obj := fun _ => Carrier X.obj.obj ⊕ Carrier Y.obj.obj
      map := fun σ => ↾Sum.map (act X.obj.obj σ) (act Y.obj.obj σ)
      map_id := fun _ => ConcreteCategory.hom_ext _ _ (fun z => by
        cases z with
        | inl x =>
          exact congrArg Sum.inl (ConcreteCategory.congr_hom (X.obj.obj.map_id (SingleObj.star C2)) x)
        | inr y =>
          exact congrArg Sum.inr (ConcreteCategory.congr_hom (Y.obj.obj.map_id (SingleObj.star C2)) y))
      map_comp := fun f g => ConcreteCategory.hom_ext _ _ (fun z => by
        cases z with
        | inl x =>
          exact congrArg Sum.inl (ConcreteCategory.congr_hom (X.obj.obj.map_comp
            (X := SingleObj.star C2) (Y := SingleObj.star C2) (Z := SingleObj.star C2) f g) x)
        | inr y =>
          exact congrArg Sum.inr (ConcreteCategory.congr_hom (Y.obj.obj.map_comp
            (X := SingleObj.star C2) (Y := SingleObj.star C2) (Z := SingleObj.star C2) f g) y)) },
    by
      have : ∀ b : Bool, Finite (cond b (Carrier X.obj.obj) (Carrier Y.obj.obj)) := fun b => by
        cases b
        · exact Y.property
        · exact X.property
      exact Finite.of_equiv (Σ b : Bool, cond b (Carrier X.obj.obj) (Carrier Y.obj.obj))
        { toFun := fun ⟨b, z⟩ => by
            cases b
            · exact Sum.inr z
            · exact Sum.inl z
          invFun := Sum.elim (fun x => ⟨true, x⟩) (fun y => ⟨false, y⟩)
          left_inv := fun ⟨b, z⟩ => by cases b <;> rfl
          right_inv := fun s => by cases s <;> rfl }⟩

/-- `freePresheaf` sends the empty finite `C2`-set to a singleton. -/
@[instance_reducible]
def freePresheaf_empty_unique : Unique (freePresheaf.obj (Opposite.op (emptyFinite C2))) where
  default := ⟨fun _ x _ => x.elim⟩
  uniq _ := rfl

/-- `freePresheaf` sends binary disjoint unions to binary products: `X ⊔ Y` is free if and only
if both `X` and `Y` are free. -/
def freePresheaf_sum_equiv (X Y : FinAct C2) :
    freePresheaf.obj (Opposite.op (sumFinAct X Y)) ≃
      freePresheaf.obj (Opposite.op X) × freePresheaf.obj (Opposite.op Y) where
  toFun h :=
    (⟨fun σ x hx => h.down σ (Sum.inl x) (congrArg Sum.inl hx)⟩,
     ⟨fun σ y hy => h.down σ (Sum.inr y) (congrArg Sum.inr hy)⟩)
  invFun p := ⟨fun σ z hz => by
    cases z with
    | inl x => exact p.1.down σ x (Sum.inl.inj hz)
    | inr y => exact p.2.down σ y (Sum.inr.inj hz)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The left-regular `C2`-set `regFin` is free, while the trivial singleton `finTriv C2 Unit`
is not free (exhibiting the coequalizer obstruction `C2 ⇉ C2 → *`). -/
theorem regFin_free_and_unit_nonfree :
    IsFreeFinAct regFin ∧ ¬ IsFreeFinAct (finTriv C2 Unit) := by
  refine ⟨fun σ b hb => ?_, fun h => swapC2_ne_one (h swapC2 () rfl)⟩
  ext x
  change σ x = x
  cases hx : x == b
  · have hne : x ≠ b := by
      intro hxb
      subst hxb
      simp at hx
    have hσx : σ x ≠ b := by
      intro heq
      exact hne (σ.injective (heq.trans hb.symm))
    cases x <;> cases b <;> cases hσ : σ _ <;> simp_all
  · have hxb : x = b := eq_of_beq hx
    subst hxb
    exact hb

/-- `freePresheaf` preserves empty and binary coproducts, yet fails to be Ind-representable:
any realizing `C2`-set `X` would satisfy `Carrier X ≃ (regFin ⟶ X) ≃ freePresheaf(regFin) = *`,
forcing `X` to have a fixed point and contradicting `freePresheaf(Unit) = ∅`. -/
theorem freePresheaf_coproducts_and_not_ind :
    Nonempty (Unique (freePresheaf.obj (Opposite.op (emptyFinite C2)))) ∧
    (∀ X Y : FinAct C2, Nonempty (freePresheaf.obj (Opposite.op (sumFinAct X Y)) ≃
      freePresheaf.obj (Opposite.op X) × freePresheaf.obj (Opposite.op Y))) ∧
    ¬ filteredRepresentables C2 freePresheaf := by
  refine ⟨⟨freePresheaf_empty_unique⟩, fun X Y => ⟨freePresheaf_sum_equiv X Y⟩, fun h => ?_⟩
  obtain ⟨X, ⟨e⟩⟩ := (essImage_iff _).mpr h
  have hFreeReg : IsFreeFinAct regFin := regFin_free_and_unit_nonfree.1
  have hNotFreeUnit : ¬ IsFreeFinAct (finTriv C2 Unit) := regFin_free_and_unit_nonfree.2
  -- From `freePresheaf(regFin) = *`, obtain a map `regFin ⟶ X` and hence a point `x₀ : Carrier X`.
  let φ : regFin.obj ⟶ X := e.inv.app (Opposite.op regFin) ⟨hFreeReg⟩
  let x₀ : Carrier X.obj := homFn _ φ false
  -- Every point `y : Carrier X` determines an equivariant map `regFin ⟶ X` sending `false ↦ y`,
  -- which must equal `φ` because `freePresheaf(regFin)` is a subsingleton.
  let mkReg (y : Carrier X.obj) : regFin.obj ⟶ X :=
    asHom _ (fun b : Bool => if b then act X.obj swapC2 y else y) (by
      intro σ b
      have hσ : σ = 1 ∨ σ = swapC2 := by
        cases h0 : σ false
        · left
          ext z
          cases z
          · exact h0
          · cases h1 : σ true
            · exact absurd (σ.injective (h0.trans h1.symm)) Bool.noConfusion
            · rfl
        · right
          ext z
          cases z
          · exact h0
          · cases h1 : σ true
            · rfl
            · exact absurd (σ.injective (h0.trans h1.symm)) Bool.noConfusion
      rcases hσ with rfl | rfl
      · have h1 (z : Carrier X.obj) : act X.obj 1 z = z :=
          ConcreteCategory.congr_hom (X.obj.map_id (SingleObj.star C2)) z
        cases b
        · exact h1 y
        · exact h1 (act X.obj swapC2 y)
      · have hswap2 : swapC2 * swapC2 = (1 : C2) := by
          ext z
          cases z <;> rfl
        have hinv (z : Carrier X.obj) : act X.obj swapC2 (act X.obj swapC2 z) = z := by
          have hm := ConcreteCategory.congr_hom (X.obj.map_comp
            (X := SingleObj.star C2) (Y := SingleObj.star C2) (Z := SingleObj.star C2)
            swapC2 swapC2) z
          change act X.obj (swapC2 * swapC2) z = _ at hm
          rw [hswap2] at hm
          exact hm.symm.trans (ConcreteCategory.congr_hom (X.obj.map_id (SingleObj.star C2)) z)
        cases b
        · rfl
        · exact hinv y)
  have hfixed (σ : C2) : act X.obj σ x₀ = x₀ := by
    have hmap : mkReg (act X.obj σ x₀) = mkReg x₀ := by
      have heq : e.hom.app (Opposite.op regFin) (mkReg (act X.obj σ x₀)) =
          e.hom.app (Opposite.op regFin) (mkReg x₀) :=
        Subsingleton.elim (α := PLift (IsFreeFinAct regFin)) _ _
      have h1 := ConcreteCategory.congr_hom (e.hom_inv_id_app (Opposite.op regFin))
        (mkReg (act X.obj σ x₀))
      have h2 := ConcreteCategory.congr_hom (e.hom_inv_id_app (Opposite.op regFin))
        (mkReg x₀)
      exact h1.symm.trans ((congrArg (e.inv.app (Opposite.op regFin)) heq).trans h2)
    exact congrArg (fun f : regFin.obj ⟶ X => homFn _ f false) hmap
  let ptMap : (finTriv C2 Unit).obj ⟶ X := asHom _ (fun _ => x₀) (fun σ _ => hfixed σ)
  exact hNotFreeUnit (e.hom.app (Opposite.op (finTriv C2 Unit)) ptMap).down

/-- The corresponding presheaf on the small finitely cocomplete model `SmallFinAct C2`. -/
def smallFreePresheaf : (SmallFinAct C2)ᵒᵖ ⥤ Type :=
  (smallFinActInclusion (G := C2)).op ⋙ freePresheaf

/-- Combining the coequalizer obstruction with `smallProbes_essImage_iff_preservesFiniteLimits`:
`smallFreePresheaf` is neither in the essential image of `smallProbes C2` nor finite-limit
preserving. -/
theorem smallFreePresheaf_not_preservesFiniteLimits :
    ¬ (smallProbes C2).essImage smallFreePresheaf ∧
    ¬ PreservesFiniteLimits smallFreePresheaf := by
  have hNotEss : ¬ (smallProbes C2).essImage smallFreePresheaf := by
    rintro ⟨X, ⟨e⟩⟩
    apply freePresheaf_coproducts_and_not_ind.2.2
    refine (essImage_iff freePresheaf).mp ⟨X, ⟨?_⟩⟩
    let E := presheafSmallEquiv (G := C2)
    exact (E.unitIso.app ((probes C2).obj X)) ≪≫
      E.inverse.mapIso ((smallProbesIsoWhisker (G := C2)).symm.app X ≪≫ e) ≪≫
      (E.unitIso.app freePresheaf).symm
  exact ⟨hNotEss, fun h => hNotEss ((smallProbes_essImage_iff_preservesFiniteLimits _).mpr h)⟩

end C2Controls

end HigherToposTheory.IndContinuousActions.Examples
