module

import HigherToposTheory.Chapter1.EnrichedModelChunks
import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

/-!
# Examples of chunks of an enriched model category (HTT Definition A.3.4.1)

Working inside the genuine excellent, combinatorial, self-enriched Kan–Quillen model category
`SSet.{0}` (HTT Example A.3.2.18), we exhibit:

1. Two distinct nontrivial proper chunks `contractibleKanNontrivial ⊊ contractibleKan` packaged
   under the full printed ambient hypotheses of `Chunk`:
   - `contractibleKan`: contractible Kan complexes (objects whose map to `⊤_ SSet.{0}` is a
     trivial Kan fibration), containing `Δ[0]`;
   - `contractibleKanNontrivial`: contractible Kan complexes with at least two `0`-simplices,
     strictly omitting `Δ[0]`.
2. Equivalence of chunks `contractibleKanNontrivialChunk.Equivalent contractibleKanChunk`,
   non-equivalence `¬ EquivalentChunks contractibleKan ⊥`, and the resulting enriched weak
   equivalence on bifibrant full subcategories via `Chunk.bifibrantInclusion_weakEquivalence`
   (HTT Remark A.3.4.3).
3. Two negative controls:
   - `terminalObjects` satisfies clause `(a)` for every finite index type `I`, but fails clause `(b)`
     at `I = Fin 2` (hence is not a chunk);
   - `isoStdSimplexOne` fails clause `(a)` at `I = Empty` via `not_kanComplex_stdSimplex_one`
     (hence is not a chunk).
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra MorphismProperty Opposite SSet
open MonoidalClosed (curry uncurry uncurry_curry uncurry_injective uncurry_natural_left
  uncurry_natural_right uncurry_pre_app uncurry_eq)
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedModelChunks
open scoped Simplicial

namespace HigherToposTheory.Examples.EnrichedModelChunks

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory isMonoidal_weakEquivalences_kan

local instance (priority := high) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

local instance (priority := high) : EnrichedCategory SSet.{0} SSet.{0} :=
  (MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}).toEnrichedCategory

private theorem sset_allCofibrant (X : SSet.{0}) : IsCofibrant X :=
  isExcellentModelCategory_kan.{0}.allCofibrant X

private theorem sset_isCombinatorial : IsCombinatorialModelCategory.{0} SSet.{0} where
  isLocallyPresentable := KanModelStructure.combinatorial.1
  exists_generatingCofibrations :=
    ⟨_, KanModelStructure.combinatorial.2.1, KanModelStructure.combinatorial.2.2.2.1⟩
  exists_generatingTrivialCofibrations :=
    ⟨_, KanModelStructure.combinatorial.2.2.1, KanModelStructure.combinatorial.2.2.2.2⟩

private theorem sset_isEnrichedModel :
    letI := isMonoidalModelCategory_of_isExcellent isExcellentModelCategory_kan.{0}
    IsEnrichedModelCategory SSet.{0} SSet.{0} :=
  @isEnrichedModelCategory_self SSet.{0} _ _ _ _
    (isMonoidalModelCategory_of_isExcellent isExcellentModelCategory_kan.{0})

/-! ### Self-enrichment evaluation and uncurrying identities on `SSet.{0}` -/

private theorem uncurry_eId (X : SSet.{0}) :
    uncurry (eId SSet.{0} X) = (ρ_ X).hom :=
  uncurry_curry (ρ_ X).hom

private theorem uncurry_tensorHom_eComp {X Y Z K L : SSet.{0}}
    (a : K ⟶ (ihom X).obj Y) (b : L ⟶ (ihom Y).obj Z) :
    uncurry ((a ⊗ₘ b) ≫ eComp SSet.{0} X Y Z) =
      (α_ X K L).inv ≫ (uncurry a ▷ L) ≫ uncurry b := by
  change uncurry ((a ⊗ₘ b) ≫ MonoidalClosed.comp X Y Z) = _
  rw [uncurry_natural_left, MonoidalClosed.comp_eq, uncurry_curry,
    MonoidalClosed.compTranspose_eq, tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq]
  rfl

private theorem uncurry_eHomWhiskerLeft {K X Y Z : SSet.{0}}
    (a : K ⟶ (ihom X).obj Y) (g : Y ⟶ Z) :
    uncurry (a ≫ eHomWhiskerLeft SSet.{0} X g) = uncurry a ≫ g := by
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft, uncurry_natural_right]

private theorem uncurry_eHomWhiskerRight {K X Y Z : SSet.{0}}
    (a : K ⟶ (ihom Y).obj Z) (f : X ⟶ Y) :
    uncurry (a ≫ eHomWhiskerRight SSet.{0} f Z) = (f ▷ K) ≫ uncurry a := by
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight, uncurry_pre_app]

private theorem ev_eId {X : SSet.{0}} (m : SimplexCategory)
    (x : X.obj (op m)) (p : (𝟙_ SSet.{0}).obj (op m)) :
    ((ihom.ev X).app X).app (op m) (x, (eId SSet.{0} X).app (op m) p) = x := by
  have h : (X ◁ eId SSet.{0} X) ≫ (ihom.ev X).app X = (ρ_ X).hom := uncurry_eId X
  exact congrArg (fun f : X ⊗ 𝟙_ SSet.{0} ⟶ X ↦ f.app (op m) (x, p)) h

private theorem ev_eComp {X Y Z : SSet.{0}} (m : SimplexCategory)
    (x : X.obj (op m)) (f : ((ihom X).obj Y).obj (op m))
    (g : ((ihom Y).obj Z).obj (op m)) :
    ((ihom.ev X).app Z).app (op m) (x, (eComp SSet.{0} X Y Z).app (op m) (f, g)) =
      ((ihom.ev Y).app Z).app (op m) (((ihom.ev X).app Y).app (op m) (x, f), g) := by
  have h := uncurry_tensorHom_eComp (𝟙 ((ihom X).obj Y)) (𝟙 ((ihom Y).obj Z))
  simp only [tensorHom_id, id_whiskerRight, Category.id_comp, uncurry_eq,
    MonoidalCategory.whiskerLeft_id] at h
  exact congrArg (fun k : X ⊗ (((ihom X).obj Y) ⊗ ((ihom Y).obj Z)) ⟶ Z ↦
    k.app (op m) (x, (f, g))) h

/-! ### Contractible Kan complexes and the enriched contractible replacement `coFreeOption` -/

private abbrev contractibleKan : ObjectProperty SSet.{0} :=
  fun X ↦ IsFibrant X ∧ WeakEquivalence (terminal.from X)

private abbrev contractibleKanNontrivial : ObjectProperty SSet.{0} :=
  fun X ↦ contractibleKan X ∧ Nontrivial (X _⦋0⦌)

private theorem trivialFibrations_terminal_from_iff {X : SSet.{0}} :
    trivialFibrations SSet.{0} (terminal.from X) ↔ contractibleKan X := by
  rw [mem_trivialFibrations_iff, contractibleKan, isFibrant_iff]

private theorem contractibleKan_of_rlp {X : SSet.{0}}
    (h : ∀ {A B : SSet.{0}} (i : A ⟶ B), Mono i → HasLiftingProperty i (terminal.from X)) :
    contractibleKan X := by
  rw [← trivialFibrations_terminal_from_iff, ← cofibrations_rlp]
  intro A B i hi
  exact h i ((SSet.modelCategoryQuillen.cofibration_iff i).1 ((cofibration_iff i).2 hi))

private theorem contractibleKan_pi {I : Type} (B : I → SSet.{0})
    (hB : ∀ i, contractibleKan (B i)) : contractibleKan (∏ᶜ B) := by
  refine contractibleKan_of_rlp fun {K L} i hi ↦ ⟨fun {u v} _ ↦ ?_⟩
  have hlift (j : I) : HasLiftingProperty i (terminal.from (B j)) := by
    have ht : trivialFibrations SSet.{0} (terminal.from (B j)) :=
      trivialFibrations_terminal_from_iff.2 (hB j)
    rw [← cofibrations_rlp] at ht
    exact ht i ((cofibration_iff i).1 ((SSet.modelCategoryQuillen.cofibration_iff i).2 hi))
  have hsq (j : I) : CommSq (u ≫ Pi.π B j) i (terminal.from (B j)) v :=
    ⟨terminal.hom_ext _ _⟩
  refine ⟨⟨Pi.lift fun j ↦ (hsq j).lift, ?_, terminal.hom_ext _ _⟩⟩
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, Pi.lift_comp_π, CommSq.fac_left]

private theorem contractibleKan_tensor {X Y : SSet.{0}}
    (hX : contractibleKan X) (hY : contractibleKan Y) : contractibleKan (X ⊗ Y) := by
  refine contractibleKan_of_rlp fun {K L} i hi ↦ ⟨fun {u v} _ ↦ ?_⟩
  have liftTo (Z : SSet.{0}) (hZ : contractibleKan Z) (u' : K ⟶ Z) :
      ∃ l : L ⟶ Z, i ≫ l = u' := by
    have ht : trivialFibrations SSet.{0} (terminal.from Z) :=
      trivialFibrations_terminal_from_iff.2 hZ
    rw [← cofibrations_rlp] at ht
    have := ht i ((cofibration_iff i).1 ((SSet.modelCategoryQuillen.cofibration_iff i).2 hi))
    have hsq : CommSq u' i (terminal.from Z) v := ⟨terminal.hom_ext _ _⟩
    exact ⟨hsq.lift, hsq.fac_left⟩
  obtain ⟨lX, hlX⟩ := liftTo X hX (u ≫ fst X Y)
  obtain ⟨lY, hlY⟩ := liftTo Y hY (u ≫ snd X Y)
  refine ⟨⟨lift lX lY, ?_, terminal.hom_ext _ _⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, hlX]
  · rw [Category.assoc, lift_snd, hlY]

private theorem trivialFibrations_fst_of_contractibleKan {X Y : SSet.{0}} (hY : contractibleKan Y) :
    trivialFibrations SSet.{0} (fst X Y) := by
  rw [← cofibrations_rlp]
  intro K L i hi
  have ht : trivialFibrations SSet.{0} (terminal.from Y) :=
    trivialFibrations_terminal_from_iff.2 hY
  rw [← cofibrations_rlp] at ht
  have := ht i hi
  refine ⟨fun {u v} hsq ↦ ?_⟩
  have hsqY : CommSq (u ≫ snd X Y) i (terminal.from Y) (terminal.from L) := ⟨terminal.hom_ext _ _⟩
  refine ⟨⟨lift v hsqY.lift, ?_, lift_fst _ _⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, hsq.w]
  · rw [Category.assoc, lift_snd, hsqY.fac_left]

private theorem fibrations_snd_of_contractibleKan {X Y : SSet.{0}} (hX : contractibleKan X) :
    fibrations SSet.{0} (snd X Y) := by
  rw [← trivialCofibrations_rlp]
  intro K L i hi
  have hf : fibrations SSet.{0} (terminal.from X) := (fibration_iff _).1 ((isFibrant_iff X).1 hX.1)
  rw [← trivialCofibrations_rlp] at hf
  have := hf i hi
  refine ⟨fun {u v} hsq ↦ ?_⟩
  have hsqX : CommSq (u ≫ fst X Y) i (terminal.from X) (terminal.from L) := ⟨terminal.hom_ext _ _⟩
  refine ⟨⟨lift hsqX.lift v, ?_, lift_snd _ _⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, hsqX.fac_left]
  · rw [Category.assoc, lift_snd, hsq.w]

private theorem trivialCofibrations_of_mono_contractibleKan {X Y : SSet.{0}} (f : X ⟶ Y)
    [Mono f] (hX : contractibleKan X) (hY : contractibleKan Y) :
    trivialCofibrations SSet.{0} f := by
  rw [mem_trivialCofibrations_iff]
  refine ⟨(SSet.modelCategoryQuillen.cofibration_iff f).2 inferInstance, ?_⟩
  have := hX.2
  have := hY.2
  have hfac : f ≫ terminal.from Y = terminal.from X := terminal.hom_ext _ _
  exact weakEquivalence_of_postcomp_of_fac hfac

private theorem nonempty_zero_of_contractibleKan {X : SSet.{0}} (hX : contractibleKan X) :
    Nonempty (X _⦋0⦌) := by
  have ht : trivialFibrations SSet.{0} (terminal.from X) :=
    trivialFibrations_terminal_from_iff.2 hX
  rw [← cofibrations_rlp] at ht
  have hi : cofibrations SSet.{0} (initial.to (Δ[0] : SSet.{0})) :=
    (cofibration_iff _).1 (sset_allCofibrant Δ[0])
  have := ht (initial.to (Δ[0] : SSet.{0})) hi
  have hsq : CommSq (initial.to X) (initial.to (Δ[0] : SSet.{0})) (terminal.from X)
      (terminal.from Δ[0]) := ⟨initial.hom_ext _ _⟩
  exact ⟨hsq.lift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))⟩

/-- Cofree simplicial set on `n ↦ Bool × Option (X _⦋n⦌)`. Always contractible, fibrant,
and equipped with an enriched-natural monomorphism `X ⟶ coFreeOption X` and at least two
`0`-simplices. -/
private def coFreeOption (X : SSet.{0}) : SSet.{0} where
  obj n := ∀ (m : SimplexCategory), (m ⟶ n.unop) → Bool × Option (X.obj (op m))
  map f := TypeCat.ofHom fun s m α ↦ s m (α ≫ f.unop)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro s; funext m α; simp
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro s; funext m α; simp

private def coFreeOptionUnit (X : SSet.{0}) : X ⟶ coFreeOption X where
  app n := TypeCat.ofHom fun x m α ↦ (true, some (X.map α.op x))
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x; funext m α
    change (true, some (X.map α.op (X.map f x))) = (true, some (X.map (α ≫ f.unop).op x))
    rw [op_comp, X.map_comp]
    rfl

private theorem mono_coFreeOptionUnit (X : SSet.{0}) : Mono (coFreeOptionUnit X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y h
  have h0 : ((coFreeOptionUnit X).app n x :
      ∀ m : SimplexCategory, (m ⟶ n.unop) → Bool × Option (X.obj (op m))) n.unop (𝟙 n.unop) =
      ((coFreeOptionUnit X).app n y :
      ∀ m : SimplexCategory, (m ⟶ n.unop) → Bool × Option (X.obj (op m))) n.unop (𝟙 n.unop) :=
    congrFun (congrFun h n.unop) (𝟙 n.unop)
  change (true, some (X.map (𝟙 n) x)) = (true, some (X.map (𝟙 n) y)) at h0
  rw [X.map_id] at h0
  exact Option.some.inj (Prod.mk.inj h0).2

private theorem contractibleKan_coFreeOption (X : SSet.{0}) : contractibleKan (coFreeOption X) := by
  classical
  refine contractibleKan_of_rlp fun {A B} i hi ↦ ⟨fun {u v} _ ↦ ?_⟩
  have hinj (m : SimplexCategory) : Function.Injective (i.app (op m)) :=
    (mono_iff_injective (i.app (op m))).1 ((NatTrans.mono_iff_mono_app i).1 hi (op m))
  let u₀ (m : SimplexCategory) (a : A.obj (op m)) : Bool × Option (X.obj (op m)) :=
    (u.app (op m) a : ∀ k, (k ⟶ m) → Bool × Option (X.obj (op k))) m (𝟙 m)
  let l₀ (m : SimplexCategory) (b : B.obj (op m)) : Bool × Option (X.obj (op m)) :=
    if h : ∃ a, i.app (op m) a = b then u₀ m (Classical.choose h) else (false, none)
  let l : B ⟶ coFreeOption X :=
    { app := fun n ↦ TypeCat.ofHom fun b m (α : m ⟶ n.unop) ↦ l₀ m (B.map α.op b)
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext
        intro b; funext m α
        change l₀ m (B.map α.op (B.map f b)) = l₀ m (B.map (α ≫ f.unop).op b)
        rw [op_comp, B.map_comp]
        rfl }
  refine ⟨⟨l, ?_, terminal.hom_ext _ _⟩⟩
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a; funext m α
  have h1 : B.map α.op (i.app n a) = i.app (op m) (A.map α.op a) :=
    (congrArg (fun k : A.obj n ⟶ B.obj (op m) ↦ k a) (i.naturality α.op)).symm
  have hl : l₀ m (i.app (op m) (A.map α.op a)) = u₀ m (A.map α.op a) := by
    dsimp only [l₀]
    have hex : ∃ a', i.app (op m) a' = i.app (op m) (A.map α.op a) := ⟨A.map α.op a, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg (u₀ m) (hinj m (Classical.choose_spec hex))
  have hu : u₀ m (A.map α.op a) = (u.app n a : ∀ k, (k ⟶ n.unop) → _) m α := by
    dsimp only [u₀]
    have hnat := congrFun (congrFun
      (congrArg (fun k : A.obj n ⟶ (coFreeOption X).obj (op m) ↦ k a) (u.naturality α.op)) m) (𝟙 m)
    change (u.app (op m) (A.map α.op a) : ∀ k, (k ⟶ m) → _) m (𝟙 m) =
      (u.app n a : ∀ k, (k ⟶ n.unop) → _) m (𝟙 m ≫ α) at hnat
    rw [Category.id_comp] at hnat
    exact hnat
  change l₀ m (B.map α.op (i.app n a)) = (u.app n a : ∀ k, (k ⟶ n.unop) → _) m α
  rw [h1, hl, hu]

private theorem nontrivial_coFreeOption_zero (X : SSet.{0}) :
    Nontrivial ((coFreeOption X) _⦋0⦌) := by
  refine ⟨⟨fun _ _ ↦ (false, none), fun _ _ ↦ (true, none), fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrFun h ⦋0⦌) (𝟙 ⦋0⦌)
  exact Bool.false_ne_true (Prod.mk.inj h0).1

/-- Enriched action of `coFreeOption` on internal Hom objects. -/
private def coFreeOptionMapUncurry (X Y : SSet.{0}) :
    coFreeOption X ⊗ (ihom X).obj Y ⟶ coFreeOption Y where
  app n := TypeCat.ofHom fun sf m (α : m ⟶ n.unop) ↦
    let p := sf.1 m α
    let f' := ((ihom X).obj Y).map α.op sf.2
    (p.1, p.2.map fun x ↦ ((ihom.ev X).app Y).app (op m) (x, f'))
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    intro sf; funext m α
    change let p := sf.1 m (α ≫ g.unop)
      let f' := ((ihom X).obj Y).map α.op (((ihom X).obj Y).map g sf.2)
      (p.1, p.2.map fun x ↦ ((ihom.ev X).app Y).app (op m) (x, f')) =
      let p := sf.1 m (α ≫ g.unop)
      let f' := ((ihom X).obj Y).map (α ≫ g.unop).op sf.2
      (p.1, p.2.map fun x ↦ ((ihom.ev X).app Y).app (op m) (x, f'))
    rw [op_comp, ((ihom X).obj Y).map_comp]
    rfl

private def coFreeOptionEnriched : EnrichedFunctor SSet.{0} SSet.{0} SSet.{0} where
  obj := coFreeOption
  map X Y := curry (coFreeOptionMapUncurry X Y)
  map_id X := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_eId]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro sf; funext m α
    have hnat : ((ihom X).obj X).map α.op ((eId SSet.{0} X).app n sf.2) =
        (eId SSet.{0} X).app (op m) ((𝟙_ SSet.{0}).map α.op sf.2) :=
      (congrArg (fun k : (𝟙_ SSet.{0}).obj n ⟶ ((ihom X).obj X).obj (op m) ↦ k sf.2)
        ((eId SSet.{0} X).naturality α.op)).symm
    change let p := sf.1 m α
      let f' := ((ihom X).obj X).map α.op ((eId SSet.{0} X).app n sf.2)
      (p.1, p.2.map fun x ↦ ((ihom.ev X).app X).app (op m) (x, f')) = sf.1 m α
    dsimp only
    rw [hnat]
    cases h : sf.1 m α with
    | mk b ox =>
      cases ox with
      | none => rfl
      | some x =>
        dsimp only [Option.map]
        rw [ev_eId]
  map_comp X Y Z := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_tensorHom_eComp, uncurry_curry, uncurry_curry]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro sfg; funext m α
    have hnat : ((ihom X).obj Z).map α.op ((eComp SSet.{0} X Y Z).app n sfg.2) =
        (eComp SSet.{0} X Y Z).app (op m)
          (((ihom X).obj Y).map α.op sfg.2.1, ((ihom Y).obj Z).map α.op sfg.2.2) :=
      (congrArg (fun k : (((ihom X).obj Y) ⊗ ((ihom Y).obj Z)).obj n ⟶ ((ihom X).obj Z).obj (op m) ↦
        k sfg.2) ((eComp SSet.{0} X Y Z).naturality α.op)).symm
    change let p := sfg.1 m α
      let fg' := ((ihom X).obj Z).map α.op ((eComp SSet.{0} X Y Z).app n sfg.2)
      (p.1, p.2.map fun x ↦ ((ihom.ev X).app Z).app (op m) (x, fg')) =
      let p := sfg.1 m α
      let f' := ((ihom X).obj Y).map α.op sfg.2.1
      let g' := ((ihom Y).obj Z).map α.op sfg.2.2
      (p.1, (p.2.map fun x ↦ ((ihom.ev X).app Y).app (op m) (x, f')).map
        fun y ↦ ((ihom.ev Y).app Z).app (op m) (y, g'))
    dsimp only
    rw [hnat]
    cases h : sfg.1 m α with
    | mk b ox =>
      cases ox with
      | none => rfl
      | some x =>
        dsimp only [Option.map]
        rw [ev_eComp]

private theorem coFreeOptionUnit_enrichedNatural (X Y : SSet.{0}) :
    eHomWhiskerLeft SSet.{0} X (coFreeOptionUnit Y) =
      coFreeOptionEnriched.map X Y ≫ eHomWhiskerRight SSet.{0} (coFreeOptionUnit X) (coFreeOption Y) := by
  apply uncurry_injective
  rw [← Category.id_comp (eHomWhiskerLeft SSet.{0} X (coFreeOptionUnit Y)),
    uncurry_eHomWhiskerLeft, uncurry_eHomWhiskerRight]
  dsimp only [coFreeOptionEnriched]
  rw [uncurry_curry]
  change (ihom.ev X).app Y ≫ coFreeOptionUnit Y =
    (coFreeOptionUnit X ▷ ((ihom X).obj Y)) ≫ coFreeOptionMapUncurry X Y
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro xf; funext m α
  change (true, some (Y.map α.op (((ihom.ev X).app Y).app n xf))) =
    (true, some (((ihom.ev X).app Y).app (op m) (X.map α.op xf.1, ((ihom X).obj Y).map α.op xf.2)))
  have hnat := congrArg (fun k : (X ⊗ (ihom X).obj Y).obj n ⟶ Y.obj (op m) ↦ k xf)
    (((ihom.ev X).app Y).naturality α.op)
  exact congrArg (fun y ↦ (true, some y)) hnat.symm

/-! ### Enriched product and coproduct functors in `SSet.{0}` -/

private def piEnrichedMap {U : ObjectProperty SSet.{0}} {I : Type} [Fintype I]
    (φ ψ : ProductFan U I) :
    (φ ⟶[SSet.{0}] ψ) ⟶ (ihom (∏ᶜ φ.target)).obj (∏ᶜ ψ.target) :=
  curry (Pi.lift fun i ↦
    (Pi.π φ.target i ⊗ₘ ProductFan.eHomTarget SSet.{0} φ ψ i) ≫
      (ihom.ev (φ.target i)).app (ψ.target i))

private theorem piEnrichedMap_whiskerLeft {U : ObjectProperty SSet.{0}} {I : Type} [Fintype I]
    (φ ψ : ProductFan U I) (i : I) :
    piEnrichedMap φ ψ ≫ eHomWhiskerLeft SSet.{0} (∏ᶜ φ.target) (Pi.π ψ.target i) =
      ProductFan.eHomTarget SSet.{0} φ ψ i ≫
        eHomWhiskerRight SSet.{0} (Pi.π φ.target i) (ψ.target i) := by
  apply uncurry_injective
  rw [uncurry_eHomWhiskerLeft, uncurry_eHomWhiskerRight, piEnrichedMap, uncurry_curry,
    Pi.lift_comp_π, tensorHom_def_assoc, ← uncurry_eq]

private def piEnrichedFunctor (U : ObjectProperty SSet.{0}) (I : Type) [Fintype I] :
    EnrichedFunctor SSet.{0} (ProductFan U I) SSet.{0} where
  obj φ := ∏ᶜ φ.target
  map φ ψ := piEnrichedMap φ ψ
  map_id φ := by
    apply uncurry_injective
    apply Pi.hom_ext
    intro i
    rw [uncurry_natural_left, piEnrichedMap, uncurry_curry, Category.assoc, Pi.lift_comp_π,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, ProductFan.eId_target,
      tensorHom_def_assoc, ← uncurry_eq, uncurry_eId, rightUnitor_naturality, uncurry_eId]
  map_comp φ ψ χ := by
    apply uncurry_injective
    apply Pi.hom_ext
    intro i
    rw [uncurry_natural_left, piEnrichedMap, uncurry_curry, Category.assoc, Pi.lift_comp_π,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, ProductFan.eComp_target,
      uncurry_tensorHom_eComp, Category.assoc, Category.assoc,
      show uncurry (piEnrichedMap ψ χ) ≫ Pi.π χ.target i =
        (Pi.π ψ.target i ⊗ₘ ProductFan.eHomTarget SSet.{0} ψ χ i) ≫
          (ihom.ev (ψ.target i)).app (χ.target i) by
        rw [piEnrichedMap, uncurry_curry, Pi.lift_comp_π],
      tensorHom_def_assoc, ← uncurry_eq ((ProductFan.eHomTarget SSet.{0} φ ψ i ⊗ₘ
        ProductFan.eHomTarget SSet.{0} ψ χ i) ≫ eComp SSet.{0} (φ.target i) (ψ.target i) (χ.target i)),
      uncurry_tensorHom_eComp]
    change Pi.π φ.target i ▷ ((φ ⟶[SSet.{0}] ψ) ⊗ (ψ ⟶[SSet.{0}] χ)) ≫
        (α_ (φ.target i) (φ ⟶[SSet.{0}] ψ) (ψ ⟶[SSet.{0}] χ)).inv ≫
          (uncurry (ProductFan.eHomTarget SSet.{0} φ ψ i) ▷ (ψ ⟶[SSet.{0}] χ)) ≫
          uncurry (ProductFan.eHomTarget SSet.{0} ψ χ i) = _
    rw [associator_inv_naturality_left_assoc,
      tensorHom_def_assoc, ← uncurry_eq (ProductFan.eHomTarget SSet.{0} ψ χ i)]
    change _ = (α_ (∏ᶜ φ.target) (φ ⟶[SSet.{0}] ψ) (ψ ⟶[SSet.{0}] χ)).inv ≫
        (uncurry (piEnrichedMap φ ψ) ▷ (ψ ⟶[SSet.{0}] χ)) ≫
        (Pi.π ψ.target i ▷ (ψ ⟶[SSet.{0}] χ)) ≫
        uncurry (ProductFan.eHomTarget SSet.{0} ψ χ i)
    rw [← comp_whiskerRight_assoc (uncurry (piEnrichedMap φ ψ)) (Pi.π ψ.target i),
      show uncurry (piEnrichedMap φ ψ) ≫ Pi.π ψ.target i =
        (Pi.π φ.target i ⊗ₘ ProductFan.eHomTarget SSet.{0} φ ψ i) ≫
          (ihom.ev (φ.target i)).app (ψ.target i) by
        rw [piEnrichedMap, uncurry_curry, Pi.lift_comp_π],
      tensorHom_def_assoc, ← uncurry_eq (ProductFan.eHomTarget SSet.{0} φ ψ i),
      comp_whiskerRight_assoc]
    rfl

private def prodEnrichedFunctor {C : Type*} [EnrichedCategory SSet.{0} C]
    (F G : EnrichedFunctor SSet.{0} C SSet.{0}) :
    EnrichedFunctor SSet.{0} C SSet.{0} where
  obj X := F.obj X ⊗ G.obj X
  map X Y := curry (lift
    ((fst (F.obj X) (G.obj X) ⊗ₘ F.map X Y) ≫ (ihom.ev (F.obj X)).app (F.obj Y))
    ((snd (F.obj X) (G.obj X) ⊗ₘ G.map X Y) ≫ (ihom.ev (G.obj X)).app (G.obj Y)))
  map_id X := by
    apply uncurry_injective
    apply CartesianMonoidalCategory.hom_ext
    · rw [uncurry_natural_left, uncurry_curry, Category.assoc, lift_fst, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.id_comp, F.map_id, tensorHom_def_assoc,
        ← uncurry_eq, uncurry_eId, rightUnitor_naturality, uncurry_eId]
    · rw [uncurry_natural_left, uncurry_curry, Category.assoc, lift_snd, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.id_comp, G.map_id, tensorHom_def_assoc,
        ← uncurry_eq, uncurry_eId, rightUnitor_naturality, uncurry_eId]
  map_comp X Y Z := by
    apply uncurry_injective
    let m (A B : C) : (A ⟶[SSet.{0}] B) ⟶ (ihom (F.obj A ⊗ G.obj A)).obj (F.obj B ⊗ G.obj B) :=
      curry (lift
        ((fst (F.obj A) (G.obj A) ⊗ₘ F.map A B) ≫ (ihom.ev (F.obj A)).app (F.obj B))
        ((snd (F.obj A) (G.obj A) ⊗ₘ G.map A B) ≫ (ihom.ev (G.obj A)).app (G.obj B)))
    have hcomp (H : EnrichedFunctor SSet.{0} C SSet.{0})
        (πX : F.obj X ⊗ G.obj X ⟶ H.obj X) (πY : F.obj Y ⊗ G.obj Y ⟶ H.obj Y)
        (πZ : F.obj Z ⊗ G.obj Z ⟶ H.obj Z)
        (hπXY : uncurry (m X Y) ≫ πY = (πX ⊗ₘ H.map X Y) ≫ (ihom.ev (H.obj X)).app (H.obj Y))
        (hπYZ : uncurry (m Y Z) ≫ πZ = (πY ⊗ₘ H.map Y Z) ≫ (ihom.ev (H.obj Y)).app (H.obj Z))
        (hπXZ : uncurry (m X Z) ≫ πZ = (πX ⊗ₘ H.map X Z) ≫ (ihom.ev (H.obj X)).app (H.obj Z)) :
        uncurry (eComp SSet.{0} X Y Z ≫ m X Z) ≫ πZ =
        uncurry ((m X Y ⊗ₘ m Y Z) ≫
          eComp SSet.{0} (F.obj X ⊗ G.obj X) (F.obj Y ⊗ G.obj Y) (F.obj Z ⊗ G.obj Z)) ≫ πZ := by
      rw [uncurry_natural_left, Category.assoc, hπXZ, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.id_comp, H.map_comp,
        uncurry_tensorHom_eComp, Category.assoc, Category.assoc, hπYZ,
        tensorHom_def_assoc, ← uncurry_eq ((H.map X Y ⊗ₘ H.map Y Z) ≫
          eComp SSet.{0} (H.obj X) (H.obj Y) (H.obj Z)),
        uncurry_tensorHom_eComp, associator_inv_naturality_left_assoc,
        tensorHom_def_assoc, ← uncurry_eq (H.map Y Z),
        ← comp_whiskerRight_assoc (uncurry (m X Y)) πY, hπXY,
        tensorHom_def_assoc, ← uncurry_eq (H.map X Y), comp_whiskerRight_assoc]
    apply CartesianMonoidalCategory.hom_ext
    · exact hcomp F (fst _ _) (fst _ _) (fst _ _)
        (by rw [uncurry_curry, lift_fst]) (by rw [uncurry_curry, lift_fst])
        (by rw [uncurry_curry, lift_fst])
    · exact hcomp G (snd _ _) (snd _ _) (snd _ _)
        (by rw [uncurry_curry, lift_snd]) (by rw [uncurry_curry, lift_snd])
        (by rw [uncurry_curry, lift_snd])

private theorem prodEnrichedFunctor_fst_nat {C : Type*} [EnrichedCategory SSet.{0} C]
    (F G : EnrichedFunctor SSet.{0} C SSet.{0}) (X Y : C) :
    (prodEnrichedFunctor F G).map X Y ≫
        eHomWhiskerLeft SSet.{0} (F.obj X ⊗ G.obj X) (fst (F.obj Y) (G.obj Y)) =
      F.map X Y ≫ eHomWhiskerRight SSet.{0} (fst (F.obj X) (G.obj X)) (F.obj Y) := by
  apply uncurry_injective
  rw [uncurry_eHomWhiskerLeft, uncurry_eHomWhiskerRight]
  change uncurry (curry _) ≫ _ = _
  rw [uncurry_curry, lift_fst, tensorHom_def_assoc, ← uncurry_eq]

private theorem prodEnrichedFunctor_snd_nat {C : Type*} [EnrichedCategory SSet.{0} C]
    (F G : EnrichedFunctor SSet.{0} C SSet.{0}) (X Y : C) :
    (prodEnrichedFunctor F G).map X Y ≫
        eHomWhiskerLeft SSet.{0} (F.obj X ⊗ G.obj X) (snd (F.obj Y) (G.obj Y)) =
      G.map X Y ≫ eHomWhiskerRight SSet.{0} (snd (F.obj X) (G.obj X)) (G.obj Y) := by
  apply uncurry_injective
  rw [uncurry_eHomWhiskerLeft, uncurry_eHomWhiskerRight]
  change uncurry (curry _) ≫ _ = _
  rw [uncurry_curry, lift_snd, tensorHom_def_assoc, ← uncurry_eq]

private def productFanApexFunctor (U : ObjectProperty SSet.{0}) (I : Type) [Fintype I] :
    EnrichedFunctor SSet.{0} (ProductFan U I) SSet.{0} where
  obj φ := φ.apex
  map φ ψ := ProductFan.eHomApex SSet.{0} φ ψ
  map_id φ := ProductFan.eId_apex φ
  map_comp φ ψ χ := ProductFan.eComp_apex φ ψ χ

private def coproductCofanApexFunctor (U : ObjectProperty SSet.{0}) (I : Type) [Fintype I] :
    EnrichedFunctor SSet.{0} (CoproductCofan U I) SSet.{0} where
  obj φ := φ.apex
  map φ ψ := CoproductCofan.eHomApex SSet.{0} φ ψ
  map_id φ := CoproductCofan.eId_apex φ
  map_comp φ ψ χ := CoproductCofan.eComp_apex φ ψ χ

private theorem preservesColimits_tensorRight (K : SSet.{0}) :
    PreservesColimitsOfSize.{0, 0} (tensorRight K) :=
  ((ihom.adjunction K).ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight K)).leftAdjoint_preservesColimits

private def sigmaEnrichedMap {U : ObjectProperty SSet.{0}} {I : Type} [Fintype I]
    (φ ψ : CoproductCofan U I) :
    (φ ⟶[SSet.{0}] ψ) ⟶ (ihom (∐ φ.source)).obj (∐ ψ.source) := by
  let := preservesColimits_tensorRight (φ ⟶[SSet.{0}] ψ)
  let c := isColimitOfPreserves (tensorRight (φ ⟶[SSet.{0}] ψ)) (coproductIsCoproduct φ.source)
  exact curry (c.desc (Cocone.mk (∐ ψ.source)
    { app := fun ⟨i⟩ ↦ (φ.source i ◁ CoproductCofan.eHomSource SSet.{0} φ ψ i) ≫
        (ihom.ev (φ.source i)).app (ψ.source i) ≫ Sigma.ι ψ.source i
      naturality := fun ⟨i⟩ ⟨j⟩ f ↦ by
        obtain rfl : i = j := Discrete.eq_of_hom f
        simp [Subsingleton.elim f (𝟙 _)] }))

private theorem sigmaEnrichedMap_whiskerRight {U : ObjectProperty SSet.{0}} {I : Type} [Fintype I]
    (φ ψ : CoproductCofan U I) (i : I) :
    CoproductCofan.eHomSource SSet.{0} φ ψ i ≫
        eHomWhiskerLeft SSet.{0} (φ.source i) (Sigma.ι ψ.source i) =
      sigmaEnrichedMap φ ψ ≫ eHomWhiskerRight SSet.{0} (Sigma.ι φ.source i) (∐ ψ.source) := by
  let := preservesColimits_tensorRight (φ ⟶[SSet.{0}] ψ)
  apply uncurry_injective
  rw [uncurry_eHomWhiskerLeft, uncurry_eHomWhiskerRight, sigmaEnrichedMap, uncurry_curry,
    uncurry_eq, Category.assoc]
  let c := isColimitOfPreserves (tensorRight (φ ⟶[SSet.{0}] ψ)) (coproductIsCoproduct φ.source)
  let s : Cocone (Discrete.functor φ.source ⋙ tensorRight (φ ⟶[SSet.{0}] ψ)) :=
    Cocone.mk (∐ ψ.source)
      { app := fun ⟨j⟩ ↦ (φ.source j ◁ CoproductCofan.eHomSource SSet.{0} φ ψ j) ≫
          (ihom.ev (φ.source j)).app (ψ.source j) ≫ Sigma.ι ψ.source j
        naturality := fun ⟨j⟩ ⟨k⟩ f ↦ by
          obtain rfl : j = k := Discrete.eq_of_hom f
          simp [Subsingleton.elim f (𝟙 _)] }
  change s.ι.app ⟨i⟩ = ((tensorRight (φ ⟶[SSet.{0}] ψ)).mapCocone
    (Cofan.mk (∐ φ.source) (Sigma.ι φ.source))).ι.app ⟨i⟩ ≫ c.desc s
  exact (c.fac s ⟨i⟩).symm

private def sigmaEnrichedFunctor (U : ObjectProperty SSet.{0}) (I : Type) [Fintype I] :
    EnrichedFunctor SSet.{0} (CoproductCofan U I) SSet.{0} where
  obj φ := ∐ φ.source
  map φ ψ := sigmaEnrichedMap φ ψ
  map_id φ := by
    let := preservesColimits_tensorRight (𝟙_ SSet.{0})
    apply uncurry_injective
    apply (isColimitOfPreserves (tensorRight (𝟙_ SSet.{0}))
      (coproductIsCoproduct φ.source)).hom_ext
    rintro ⟨i⟩
    have hL : (Sigma.ι φ.source i ▷ 𝟙_ SSet.{0}) ≫
        uncurry (eId SSet.{0} φ ≫ sigmaEnrichedMap φ φ) =
        (ρ_ (φ.source i)).hom ≫ Sigma.ι φ.source i := by
      rw [← uncurry_eHomWhiskerRight, Category.assoc, ← sigmaEnrichedMap_whiskerRight,
        ← Category.assoc, CoproductCofan.eId_source, uncurry_eHomWhiskerLeft, uncurry_eId]
    have hR : (Sigma.ι φ.source i ▷ 𝟙_ SSet.{0}) ≫ uncurry (eId SSet.{0} (∐ φ.source)) =
        (ρ_ (φ.source i)).hom ≫ Sigma.ι φ.source i := by
      rw [uncurry_eId, rightUnitor_naturality]
    exact hL.trans hR.symm
  map_comp φ ψ χ := by
    let := preservesColimits_tensorRight ((φ ⟶[SSet.{0}] ψ) ⊗ (ψ ⟶[SSet.{0}] χ))
    apply uncurry_injective
    apply (isColimitOfPreserves (tensorRight ((φ ⟶[SSet.{0}] ψ) ⊗ (ψ ⟶[SSet.{0}] χ)))
      (coproductIsCoproduct φ.source)).hom_ext
    rintro ⟨i⟩
    have hL : (Sigma.ι φ.source i ▷ ((φ ⟶[SSet.{0}] ψ) ⊗ (ψ ⟶[SSet.{0}] χ))) ≫
        uncurry (eComp SSet.{0} φ ψ χ ≫ sigmaEnrichedMap φ χ) =
        (α_ (φ.source i) (φ ⟶[SSet.{0}] ψ) (ψ ⟶[SSet.{0}] χ)).inv ≫
          (uncurry (CoproductCofan.eHomSource SSet.{0} φ ψ i) ▷ (ψ ⟶[SSet.{0}] χ)) ≫
          uncurry (CoproductCofan.eHomSource SSet.{0} ψ χ i) ≫ Sigma.ι χ.source i := by
      rw [← uncurry_eHomWhiskerRight, Category.assoc, ← sigmaEnrichedMap_whiskerRight,
        ← Category.assoc, CoproductCofan.eComp_source, uncurry_eHomWhiskerLeft,
        uncurry_tensorHom_eComp, Category.assoc, Category.assoc]
      rfl
    have hR : (Sigma.ι φ.source i ▷ ((φ ⟶[SSet.{0}] ψ) ⊗ (ψ ⟶[SSet.{0}] χ))) ≫
        uncurry ((sigmaEnrichedMap φ ψ ⊗ₘ sigmaEnrichedMap ψ χ) ≫
          eComp SSet.{0} (∐ φ.source) (∐ ψ.source) (∐ χ.source)) =
        (α_ (φ.source i) (φ ⟶[SSet.{0}] ψ) (ψ ⟶[SSet.{0}] χ)).inv ≫
          (uncurry (CoproductCofan.eHomSource SSet.{0} φ ψ i) ▷ (ψ ⟶[SSet.{0}] χ)) ≫
          uncurry (CoproductCofan.eHomSource SSet.{0} ψ χ i) ≫ Sigma.ι χ.source i := by
      rw [uncurry_tensorHom_eComp, associator_inv_naturality_left_assoc,
        ← comp_whiskerRight_assoc]
      have hfac1 : (Sigma.ι φ.source i ▷ (φ ⟶[SSet.{0}] ψ)) ≫ uncurry (sigmaEnrichedMap φ ψ) =
          uncurry (CoproductCofan.eHomSource SSet.{0} φ ψ i) ≫ Sigma.ι ψ.source i := by
        rw [← uncurry_eHomWhiskerRight, ← sigmaEnrichedMap_whiskerRight, uncurry_eHomWhiskerLeft]
      have hfac2 : (Sigma.ι ψ.source i ▷ (ψ ⟶[SSet.{0}] χ)) ≫ uncurry (sigmaEnrichedMap ψ χ) =
          uncurry (CoproductCofan.eHomSource SSet.{0} ψ χ i) ≫ Sigma.ι χ.source i := by
        rw [← uncurry_eHomWhiskerRight, ← sigmaEnrichedMap_whiskerRight, uncurry_eHomWhiskerLeft]
      rw [hfac1, comp_whiskerRight_assoc, hfac2]
    exact hL.trans hR.symm

/-! ### Generic enriched chunk builder for subproperties of `contractibleKan` -/

private theorem isChunk_of_contractibleKan_closed {U : ObjectProperty SSet.{0}}
    (hsub : U ≤ contractibleKan)
    (hprod : ∀ (I : Type) [Fintype I] (φ : ProductFan U I), U (φ.apex ⊗ ∏ᶜ φ.target))
    (hcoprod : ∀ (I : Type) [Fintype I] (φ : CoproductCofan U I),
      U (φ.apex ⊗ coFreeOption (∐ φ.source))) :
    IsChunk SSet.{0} U where
  productFactorization I _ := by
    rw [hasEnrichedProductFactorization_iff]
    let M := prodEnrichedFunctor (productFanApexFunctor U I) (piEnrichedFunctor U I)
    let mid : EnrichedFunctor SSet.{0} (ProductFan U I) U.FullSubcategory :=
      { obj := fun φ ↦ ⟨M.obj φ, hprod I φ⟩
        map := fun φ ψ ↦ M.map φ ψ
        map_id := fun φ ↦ M.map_id φ
        map_comp := fun φ ψ χ ↦ M.map_comp φ ψ χ }
    have hfst (φ ψ : ProductFan U I) :
        M.map φ ψ ≫ eHomWhiskerLeft SSet.{0} (φ.apex ⊗ ∏ᶜ φ.target) (fst ψ.apex (∏ᶜ ψ.target)) =
          ProductFan.eHomApex SSet.{0} φ ψ ≫
            eHomWhiskerRight SSet.{0} (fst φ.apex (∏ᶜ φ.target)) ψ.apex :=
      prodEnrichedFunctor_fst_nat (productFanApexFunctor U I) (piEnrichedFunctor U I) φ ψ
    have hsnd (φ ψ : ProductFan U I) :
        M.map φ ψ ≫ eHomWhiskerLeft SSet.{0} (φ.apex ⊗ ∏ᶜ φ.target) (snd ψ.apex (∏ᶜ ψ.target)) =
          piEnrichedMap φ ψ ≫
            eHomWhiskerRight SSet.{0} (snd φ.apex (∏ᶜ φ.target)) (∏ᶜ ψ.target) :=
      prodEnrichedFunctor_snd_nat (productFanApexFunctor U I) (piEnrichedFunctor U I) φ ψ
    have hpi (φ ψ : ProductFan U I) (i : I) :
        M.map φ ψ ≫ eHomWhiskerLeft SSet.{0} (φ.apex ⊗ ∏ᶜ φ.target)
            (snd ψ.apex (∏ᶜ ψ.target) ≫ Pi.π ψ.target i) =
          ProductFan.eHomTarget SSet.{0} φ ψ i ≫
            eHomWhiskerRight SSet.{0} (snd φ.apex (∏ᶜ φ.target) ≫ Pi.π φ.target i) (ψ.target i) := by
      rw [eHomWhiskerLeft_comp, ← Category.assoc, hsnd, Category.assoc,
        ← eHom_whisker_exchange, ← Category.assoc, piEnrichedMap_whiskerLeft, Category.assoc,
        ← eHomWhiskerRight_comp]
    refine ⟨mid, fun φ ↦ lift (𝟙 φ.apex) (Pi.lift φ.mor), fun φ ↦ snd φ.apex (∏ᶜ φ.target),
      fun φ ↦ ?_, fun φ ↦ fibrations_snd_of_contractibleKan (hsub _ φ.apex_mem),
      fun φ ↦ lift_snd _ _, fun φ ψ ↦ ?_, fun φ ψ i ↦ hpi φ ψ i⟩
    · have : Mono (lift (𝟙 φ.apex) (Pi.lift φ.mor)) := by
        refine ⟨fun f g hfg ↦ ?_⟩
        have h := congrArg (· ≫ fst φ.apex (∏ᶜ φ.target)) hfg
        simpa only [Category.assoc, lift_fst, Category.comp_id] using h
      exact trivialCofibrations_of_mono_contractibleKan _ (hsub _ φ.apex_mem) (hsub _ (hprod I φ))
    · change ProductFan.eHomApex SSet.{0} φ ψ ≫
          eHomWhiskerLeft SSet.{0} φ.apex (lift (𝟙 ψ.apex) (Pi.lift ψ.mor)) =
        M.map φ ψ ≫ eHomWhiskerRight SSet.{0} (lift (𝟙 φ.apex) (Pi.lift φ.mor)) (ψ.apex ⊗ ∏ᶜ ψ.target)
      apply uncurry_injective
      rw [uncurry_eHomWhiskerLeft, uncurry_eHomWhiskerRight]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, ← uncurry_eHomWhiskerLeft,
          ← uncurry_eHomWhiskerRight]
        change uncurry (ProductFan.eHomApex SSet.{0} φ ψ) =
          uncurry ((M.map φ ψ ≫ eHomWhiskerLeft SSet.{0} (φ.apex ⊗ ∏ᶜ φ.target)
              (fst ψ.apex (∏ᶜ ψ.target))) ≫
            eHomWhiskerRight SSet.{0} (lift (𝟙 φ.apex) (Pi.lift φ.mor)) ψ.apex)
        rw [hfst, Category.assoc, ← eHomWhiskerRight_comp, lift_fst, eHomWhiskerRight_id,
          Category.comp_id]
      · apply Pi.hom_ext
        intro i
        rw [Category.assoc, Category.assoc, lift_snd_assoc, Pi.lift_comp_π, Category.assoc,
          Category.assoc, ← uncurry_eHomWhiskerLeft, ← uncurry_eHomWhiskerLeft,
          ← uncurry_eHomWhiskerRight]
        change uncurry (ProductFan.eHomApex SSet.{0} φ ψ ≫
            eHomWhiskerLeft SSet.{0} φ.apex (ψ.mor i)) =
          uncurry ((M.map φ ψ ≫ eHomWhiskerLeft SSet.{0} (φ.apex ⊗ ∏ᶜ φ.target)
              (snd ψ.apex (∏ᶜ ψ.target)) ≫
            eHomWhiskerLeft SSet.{0} (φ.apex ⊗ ∏ᶜ φ.target) (Pi.π ψ.target i)) ≫
            eHomWhiskerRight SSet.{0} (lift (𝟙 φ.apex) (Pi.lift φ.mor)) (ψ.target i))
        rw [← eHomWhiskerLeft_comp, hpi, Category.assoc, ← eHomWhiskerRight_comp, lift_snd_assoc,
          Pi.lift_comp_π, ProductFan.eHom_comm]
  coproductFactorization I _ := by
    rw [hasEnrichedCoproductFactorization_iff]
    let K := (sigmaEnrichedFunctor U I).comp SSet.{0} coFreeOptionEnriched
    let M := prodEnrichedFunctor (coproductCofanApexFunctor U I) K
    let mid : EnrichedFunctor SSet.{0} (CoproductCofan U I) U.FullSubcategory :=
      { obj := fun φ ↦ ⟨M.obj φ, hcoprod I φ⟩
        map := fun φ ψ ↦ M.map φ ψ
        map_id := fun φ ↦ M.map_id φ
        map_comp := fun φ ψ χ ↦ M.map_comp φ ψ χ }
    have hfst (φ ψ : CoproductCofan U I) :
        M.map φ ψ ≫ eHomWhiskerLeft SSet.{0} (φ.apex ⊗ coFreeOption (∐ φ.source))
            (fst ψ.apex (coFreeOption (∐ ψ.source))) =
          CoproductCofan.eHomApex SSet.{0} φ ψ ≫
            eHomWhiskerRight SSet.{0} (fst φ.apex (coFreeOption (∐ φ.source))) ψ.apex :=
      prodEnrichedFunctor_fst_nat (coproductCofanApexFunctor U I) K φ ψ
    have hsnd (φ ψ : CoproductCofan U I) :
        M.map φ ψ ≫ eHomWhiskerLeft SSet.{0} (φ.apex ⊗ coFreeOption (∐ φ.source))
            (snd ψ.apex (coFreeOption (∐ ψ.source))) =
          (sigmaEnrichedMap φ ψ ≫ coFreeOptionEnriched.map (∐ φ.source) (∐ ψ.source)) ≫
            eHomWhiskerRight SSet.{0} (snd φ.apex (coFreeOption (∐ φ.source)))
              (coFreeOption (∐ ψ.source)) :=
      prodEnrichedFunctor_snd_nat (coproductCofanApexFunctor U I) K φ ψ
    refine ⟨mid, fun φ ↦ lift (Sigma.desc φ.mor) (coFreeOptionUnit (∐ φ.source)),
      fun φ ↦ fst φ.apex (coFreeOption (∐ φ.source)), fun φ ↦ ?_,
      fun φ ↦ trivialFibrations_fst_of_contractibleKan (contractibleKan_coFreeOption _),
      fun φ ↦ lift_fst _ _, fun φ ψ i ↦ ?_, fun φ ψ ↦ hfst φ ψ⟩
    · have : Mono (lift (Sigma.desc φ.mor) (coFreeOptionUnit (∐ φ.source))) := by
        have := mono_coFreeOptionUnit (∐ φ.source)
        refine ⟨fun f g hfg ↦ ?_⟩
        have h := congrArg (· ≫ snd φ.apex (coFreeOption (∐ φ.source))) hfg
        simp only [Category.assoc, lift_snd] at h
        exact (cancel_mono (coFreeOptionUnit (∐ φ.source))).1 h
      exact (cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 this)
    · change CoproductCofan.eHomSource SSet.{0} φ ψ i ≫
          eHomWhiskerLeft SSet.{0} (φ.source i)
            (Sigma.ι ψ.source i ≫ lift (Sigma.desc ψ.mor) (coFreeOptionUnit (∐ ψ.source))) =
        M.map φ ψ ≫ eHomWhiskerRight SSet.{0}
          (Sigma.ι φ.source i ≫ lift (Sigma.desc φ.mor) (coFreeOptionUnit (∐ φ.source)))
          (ψ.apex ⊗ coFreeOption (∐ ψ.source))
      apply uncurry_injective
      rw [uncurry_eHomWhiskerLeft, uncurry_eHomWhiskerRight]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, lift_fst, Sigma.ι_comp_desc, Category.assoc,
          ← uncurry_eHomWhiskerLeft, ← uncurry_eHomWhiskerLeft, ← uncurry_eHomWhiskerRight]
        change uncurry (CoproductCofan.eHomSource SSet.{0} φ ψ i ≫
            eHomWhiskerLeft SSet.{0} (φ.source i) (ψ.mor i)) =
          uncurry ((M.map φ ψ ≫ eHomWhiskerLeft SSet.{0} (φ.apex ⊗ coFreeOption (∐ φ.source))
              (fst ψ.apex (coFreeOption (∐ ψ.source)))) ≫
            eHomWhiskerRight SSet.{0} (Sigma.ι φ.source i ≫
              lift (Sigma.desc φ.mor) (coFreeOptionUnit (∐ φ.source))) ψ.apex)
        rw [hfst, Category.assoc, ← eHomWhiskerRight_comp, Category.assoc, lift_fst,
          Sigma.ι_comp_desc, CoproductCofan.eHom_comm]
      · rw [Category.assoc, Category.assoc, lift_snd, Category.assoc,
          ← uncurry_eHomWhiskerLeft, ← uncurry_eHomWhiskerLeft, ← uncurry_eHomWhiskerRight]
        change uncurry (CoproductCofan.eHomSource SSet.{0} φ ψ i ≫
            eHomWhiskerLeft SSet.{0} (φ.source i) (Sigma.ι ψ.source i ≫ coFreeOptionUnit (∐ ψ.source))) =
          uncurry ((M.map φ ψ ≫ eHomWhiskerLeft SSet.{0} (φ.apex ⊗ coFreeOption (∐ φ.source))
              (snd ψ.apex (coFreeOption (∐ ψ.source)))) ≫
            eHomWhiskerRight SSet.{0} (Sigma.ι φ.source i ≫
              lift (Sigma.desc φ.mor) (coFreeOptionUnit (∐ φ.source))) (coFreeOption (∐ ψ.source)))
        rw [hsnd, Category.assoc, ← eHomWhiskerRight_comp]
        have hcomp : (Sigma.ι φ.source i ≫ lift (Sigma.desc φ.mor) (coFreeOptionUnit (∐ φ.source))) ≫
            snd φ.apex (coFreeOption (∐ φ.source)) =
            Sigma.ι φ.source i ≫ coFreeOptionUnit (∐ φ.source) := by
          rw [Category.assoc, lift_snd]
        rw [hcomp]
        congr 1
        rw [eHomWhiskerLeft_comp, ← Category.assoc, sigmaEnrichedMap_whiskerRight,
          Category.assoc, ← eHom_whisker_exchange, ← Category.assoc,
          coFreeOptionUnit_enrichedNatural, Category.assoc, Category.assoc, eHomWhiskerRight_comp,
          Category.assoc]

/-! ### Positive witnesses: two distinct equivalent proper chunks in `SSet.{0}` -/

private theorem isChunk_contractibleKan : IsChunk SSet.{0} contractibleKan :=
  isChunk_of_contractibleKan_closed (fun _ h ↦ h)
    (fun _ _ φ ↦ contractibleKan_tensor φ.apex_mem (contractibleKan_pi φ.target φ.target_mem))
    (fun _ _ φ ↦ contractibleKan_tensor φ.apex_mem (contractibleKan_coFreeOption _))

private theorem isChunk_contractibleKanNontrivial : IsChunk SSet.{0} contractibleKanNontrivial :=
  isChunk_of_contractibleKan_closed (fun _ h ↦ h.1)
    (fun _ _ φ ↦ by
      refine ⟨contractibleKan_tensor φ.apex_mem.1
          (contractibleKan_pi φ.target fun i ↦ (φ.target_mem i).1), ?_⟩
      obtain ⟨x, y, hxy⟩ := φ.apex_mem.2
      have hne (i : _) : Nonempty ((φ.target i) _⦋0⦌) :=
        nonempty_zero_of_contractibleKan (φ.target_mem i).1
      let pt : (∏ᶜ φ.target) _⦋0⦌ :=
        (Pi.lift fun i ↦ @SSet.const (Δ[0] : SSet.{0}) (φ.target i) (Classical.choice (hne i))).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
      exact ⟨(x, pt), (y, pt), fun h ↦ hxy (Prod.mk.inj h).1⟩)
    (fun _ _ φ ↦ by
      refine ⟨contractibleKan_tensor φ.apex_mem.1 (contractibleKan_coFreeOption _), ?_⟩
      obtain ⟨x, y, hxy⟩ := φ.apex_mem.2
      obtain ⟨z, _, _⟩ := nontrivial_coFreeOption_zero (∐ φ.source)
      exact ⟨(x, z), (y, z), fun h ↦ hxy (Prod.mk.inj h).1⟩)

private def contractibleKanChunk :
    Chunk SSet.{0} isExcellentModelCategory_kan.{0} SSet.{0}
      sset_isCombinatorial sset_isEnrichedModel where
  subcategory := contractibleKan
  isChunk := isChunk_contractibleKan

private def contractibleKanNontrivialChunk :
    Chunk SSet.{0} isExcellentModelCategory_kan.{0} SSet.{0}
      sset_isCombinatorial sset_isEnrichedModel where
  subcategory := contractibleKanNontrivial
  isChunk := isChunk_contractibleKanNontrivial

private theorem deltaZero_mem_contractibleKan : contractibleKan (Δ[0] : SSet.{0}) := by
  have : IsIso (terminal.from (Δ[0] : SSet.{0})) :=
    (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).isIso_hom
  rw [← trivialFibrations_terminal_from_iff, ← Category.comp_id (terminal.from (Δ[0] : SSet.{0}))]
  exact ((trivialFibrations SSet.{0}).cancel_left_of_respectsIso _ _).2
    ((trivialFibrations SSet.{0}).id_mem _)

private theorem deltaZero_notMem_contractibleKanNontrivial :
    ¬ contractibleKanNontrivial (Δ[0] : SSet.{0}) := by
  rintro ⟨_, ⟨x, y, hxy⟩⟩
  exact hxy (stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))

private theorem coFreeOption_deltaZero_mem_nontrivial :
    contractibleKanNontrivial (coFreeOption (Δ[0] : SSet.{0})) :=
  ⟨contractibleKan_coFreeOption _, nontrivial_coFreeOption_zero _⟩

private theorem contractibleKanNontrivialChunk_equivalent :
    contractibleKanNontrivialChunk.Equivalent contractibleKanChunk := by
  rw [Chunk.Equivalent, equivalentChunks_iff_forall]
  refine ⟨fun X hX ↦ ⟨X, hX.1, ⟨Iso.refl _⟩⟩, fun X hX ↦ ?_⟩
  refine ⟨coFreeOption (Δ[0] : SSet.{0}), coFreeOption_deltaZero_mem_nontrivial, ?_⟩
  have : IsIso ((weakEquivalences SSet.{0}).Q.map (terminal.from X)) :=
    Localization.inverts (weakEquivalences SSet.{0}).Q (weakEquivalences SSet.{0}) _
      ((weakEquivalence_iff _).1 hX.2)
  have : IsIso ((weakEquivalences SSet.{0}).Q.map
      (terminal.from (coFreeOption (Δ[0] : SSet.{0})))) :=
    Localization.inverts (weakEquivalences SSet.{0}).Q (weakEquivalences SSet.{0}) _
      ((weakEquivalence_iff _).1 (contractibleKan_coFreeOption _).2)
  exact ⟨asIso ((weakEquivalences SSet.{0}).Q.map
      (terminal.from (coFreeOption (Δ[0] : SSet.{0})))) ≪≫
    (asIso ((weakEquivalences SSet.{0}).Q.map (terminal.from X))).symm⟩

/-- Positive witness 1: `contractibleKanNontrivial` is a strictly smaller chunk than
`contractibleKan` (omitting `Δ[0]`, containing `coFreeOption Δ[0]`), yet the two chunks are
equivalent in the homotopy category `h(SSet.{0})`. -/
example :
    contractibleKanNontrivialChunk.subcategory ≤ contractibleKanChunk.subcategory ∧
    contractibleKanChunk.subcategory (Δ[0] : SSet.{0}) ∧
    ¬ contractibleKanNontrivialChunk.subcategory (Δ[0] : SSet.{0}) ∧
    contractibleKanNontrivialChunk.Equivalent contractibleKanChunk :=
  ⟨fun _ h ↦ h.1, deltaZero_mem_contractibleKan, deltaZero_notMem_contractibleKanNontrivial,
    contractibleKanNontrivialChunk_equivalent⟩

/-- Positive witness 2: the bifibrant full subcategory inclusion
`contractibleKanNontrivial° ↪ contractibleKan°` is an enriched weak equivalence (HTT Remark
A.3.4.3), while `contractibleKan` is not equivalent to the empty chunk `⊥`. -/
example :
    enrichedWeakEquivalences SSet.{0}
      (bifibrantFullSubcategoryInclusion SSet.{0}
        (show contractibleKanNontrivialChunk.subcategory ≤ contractibleKanChunk.subcategory from
          fun _ h ↦ h.1)) ∧
    ¬ EquivalentChunks contractibleKanChunk.subcategory ⊥ := by
  refine ⟨contractibleKanNontrivialChunk.bifibrantInclusion_weakEquivalence
    (fun _ h ↦ h.1) contractibleKanNontrivialChunk_equivalent, ?_⟩
  intro hbot
  obtain ⟨Y, hY, _⟩ := ((equivalentChunks_iff_forall _ _).1 hbot).1 _ deltaZero_mem_contractibleKan
  exact hY

/-! ### Negative control 1: satisfies clause `(a)` for all finite `I`, fails clause `(b)` at `Fin 2` -/

private abbrev terminalObjects : ObjectProperty SSet.{0} :=
  fun X ↦ Nonempty (IsTerminal X)

private def isTerminal_pi {I : Type} (B : I → SSet.{0})
    (hB : ∀ i, Nonempty (IsTerminal (B i))) : IsTerminal (∏ᶜ B) :=
  IsTerminal.ofUniqueHom (fun Z ↦ Pi.lift fun i ↦ (Classical.choice (hB i)).from Z) fun Z f ↦ by
    apply Pi.hom_ext
    intro i
    exact (Classical.choice (hB i)).hom_ext _ _

/-- Negative control 1: the full subcategory of terminal simplicial sets satisfies clause `(a)` for
every finite index type `I`, but fails clause `(b)` for `I = Fin 2` (and hence is not a chunk). -/
example :
    (∀ (I : Type) [Fintype I], HasEnrichedProductFactorization SSet.{0} terminalObjects I) ∧
    ¬ HasEnrichedCoproductFactorization SSet.{0} terminalObjects (Fin 2) ∧
    ¬ IsChunk SSet.{0} terminalObjects := by
  have ha : ∀ (I : Type) [Fintype I], HasEnrichedProductFactorization SSet.{0} terminalObjects I := by
    intro I _
    rw [hasEnrichedProductFactorization_iff]
    let mid : EnrichedFunctor SSet.{0} (ProductFan terminalObjects I) terminalObjects.FullSubcategory :=
      { obj := fun φ ↦ ⟨φ.apex, φ.apex_mem⟩
        map := fun φ ψ ↦ ProductFan.eHomApex SSet.{0} φ ψ
        map_id := fun φ ↦ ProductFan.eId_apex φ
        map_comp := fun φ ψ χ ↦ ProductFan.eComp_apex φ ψ χ }
    refine ⟨mid, fun φ ↦ 𝟙 φ.apex, fun φ ↦ Pi.lift φ.mor,
      fun φ ↦ (trivialCofibrations SSet.{0}).id_mem φ.apex,
      fun φ ↦ ?_, fun φ ↦ Category.id_comp _,
      fun φ ψ ↦ ?_, fun φ ψ i ↦ ?_⟩
    · have hT1 := Classical.choice φ.apex_mem
      have hT2 := isTerminal_pi φ.target φ.target_mem
      let e : φ.apex ≅ ∏ᶜ φ.target := hT1.uniqueUpToIso hT2
      have hEq : Pi.lift φ.mor = e.hom := hT2.hom_ext _ _
      change fibrations SSet.{0} (Pi.lift φ.mor)
      rw [hEq, ← Category.comp_id e.hom]
      exact ((fibrations SSet.{0}).cancel_left_of_respectsIso _ _).2 ((fibrations SSet.{0}).id_mem _)
    · change ProductFan.eHomApex SSet.{0} φ ψ ≫ eHomWhiskerLeft SSet.{0} φ.apex (𝟙 ψ.apex) =
        ProductFan.eHomApex SSet.{0} φ ψ ≫ eHomWhiskerRight SSet.{0} (𝟙 φ.apex) ψ.apex
      rw [eHomWhiskerLeft_id, eHomWhiskerRight_id]
    · change ProductFan.eHomApex SSet.{0} φ ψ ≫
          eHomWhiskerLeft SSet.{0} φ.apex (Pi.lift ψ.mor ≫ Pi.π ψ.target i) =
        ProductFan.eHomTarget SSet.{0} φ ψ i ≫
          eHomWhiskerRight SSet.{0} (Pi.lift φ.mor ≫ Pi.π φ.target i) (ψ.target i)
      rw [Pi.lift_comp_π, Pi.lift_comp_π, ProductFan.eHom_comm]
  have hnb : ¬ HasEnrichedCoproductFactorization SSet.{0} terminalObjects (Fin 2) := by
    intro hb
    rw [hasEnrichedCoproductFactorization_iff] at hb
    obtain ⟨mid, p, _, hp, _, _, _, _⟩ := hb
    let φ : CoproductCofan terminalObjects (Fin 2) :=
      { apex := Δ[0]
        apex_mem := ⟨stdSimplex.isTerminalObj₀⟩
        source := fun _ ↦ Δ[0]
        source_mem := fun _ ↦ ⟨stdSimplex.isTerminalObj₀⟩
        mor := fun _ ↦ 𝟙 Δ[0] }
    have hmono : Mono (p φ) :=
      (SSet.modelCategoryQuillen.cofibration_iff (p φ)).1 ((cofibration_iff (p φ)).2 (hp φ))
    have hinj : Function.Injective ((p φ).app (op ⦋0⦌)) :=
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app (p φ)).1 hmono (op ⦋0⦌))
    have hT := Classical.choice (mid.obj φ).property
    let v0 : (∐ φ.source) _⦋0⦌ :=
      (Sigma.ι φ.source (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    let v1 : (∐ φ.source) _⦋0⦌ :=
      (Sigma.ι φ.source (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    have hneq : v0 ≠ v1 := by
      intro heq
      let g : (∐ φ.source) ⟶ (Δ[1] : SSet.{0}) :=
        Sigma.desc fun i : Fin 2 ↦ @SSet.const (Δ[0] : SSet.{0}) (Δ[1] : SSet.{0})
          (stdSimplex.obj₀Equiv.symm i)
      have h01 := congrArg (g.app (op ⦋0⦌)) heq
      have h0 : g.app (op ⦋0⦌) v0 = stdSimplex.obj₀Equiv.symm (0 : Fin 2) :=
        congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
          (Sigma.ι_comp_desc (fun i : Fin 2 ↦ @SSet.const (Δ[0] : SSet.{0}) (Δ[1] : SSet.{0})
            (stdSimplex.obj₀Equiv.symm i)) (0 : Fin 2))
      have h1 : g.app (op ⦋0⦌) v1 = stdSimplex.obj₀Equiv.symm (1 : Fin 2) :=
        congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
          (Sigma.ι_comp_desc (fun i : Fin 2 ↦ @SSet.const (Δ[0] : SSet.{0}) (Δ[1] : SSet.{0})
            (stdSimplex.obj₀Equiv.symm i)) (1 : Fin 2))
      rw [h0, h1] at h01
      exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h01)
    have hsub : Subsingleton ((mid.obj φ).obj _⦋0⦌) := by
      let e : (mid.obj φ).obj ≅ (Δ[0] : SSet.{0}) := hT.uniqueUpToIso stdSimplex.isTerminalObj₀
      refine ⟨fun a b ↦ ?_⟩
      have h' : e.hom.app (op ⦋0⦌) a = e.hom.app (op ⦋0⦌) b :=
        stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      have h'' := congrArg (e.inv.app (op ⦋0⦌)) h'
      have hinv (x : (mid.obj φ).obj _⦋0⦌) : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
        congrArg (fun f : (mid.obj φ).obj ⟶ (mid.obj φ).obj ↦ f.app (op ⦋0⦌) x) e.hom_inv_id
      rw [hinv, hinv] at h''
      exact h''
    exact hneq (hinj (Subsingleton.elim _ _))
  exact ⟨ha, hnb, fun h ↦ hnb (h.coproductFactorization (Fin 2))⟩

/-! ### Negative control 2: fails clause `(a)` at `Empty` via `not_kanComplex_stdSimplex_one` -/

private abbrev isoStdSimplexOne : ObjectProperty SSet.{0} :=
  fun X ↦ Nonempty (X ≅ (Δ[1] : SSet.{0}))

/-- Negative control 2: the isomorphism class of `Δ[1]` fails clause `(a)` already at `I = Empty`
because `Δ[1]` is not a Kan complex (`not_kanComplex_stdSimplex_one`). -/
example :
    ¬ HasEnrichedProductFactorization SSet.{0} isoStdSimplexOne Empty ∧
    ¬ IsChunk SSet.{0} isoStdSimplexOne := by
  have hna : ¬ HasEnrichedProductFactorization SSet.{0} isoStdSimplexOne Empty := by
    intro ha
    rw [hasEnrichedProductFactorization_iff] at ha
    obtain ⟨mid, _, q, _, hq, _, _, _⟩ := ha
    let φ : ProductFan isoStdSimplexOne Empty :=
      { apex := Δ[1]
        apex_mem := ⟨Iso.refl _⟩
        target := Empty.elim
        target_mem := fun i ↦ i.elim
        mor := fun i ↦ i.elim }
    obtain ⟨e⟩ := (mid.obj φ).property
    have hT : IsTerminal (∏ᶜ (Empty.elim : Empty → SSet.{0})) :=
      IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun i : Empty ↦ i.elim) fun _ _ ↦ by
        apply Pi.hom_ext; intro i; exact i.elim
    let tIso : (∏ᶜ (Empty.elim : Empty → SSet.{0})) ≅ ⊤_ SSet.{0} :=
      hT.uniqueUpToIso terminalIsTerminal
    have hf : fibrations SSet.{0} (e.inv ≫ q φ ≫ tIso.hom) :=
      ((fibrations SSet.{0}).cancel_left_of_respectsIso _ _).2
        (((fibrations SSet.{0}).cancel_right_of_respectsIso _ _).2 (hq φ))
    rw [terminal.hom_ext (e.inv ≫ q φ ≫ tIso.hom) (terminal.from Δ[1])] at hf
    have hfib : IsFibrant (Δ[1] : SSet.{0}) := (isFibrant_iff _).2 ((fibration_iff _).2 hf)
    exact not_kanComplex_stdSimplex_one
      ((kanQuillen_isFibrant_iff_kanComplex (Δ[1] : SSet.{0})).1 hfib)
  exact ⟨hna, fun h ↦ hna (h.productFactorization Empty)⟩

end

end HigherToposTheory.Examples.EnrichedModelChunks
