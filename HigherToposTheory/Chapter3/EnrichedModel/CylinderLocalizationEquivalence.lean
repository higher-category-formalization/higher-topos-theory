module

public import HigherToposTheory.Chapter3.EnrichedModel.CylinderLocalization
public import HigherToposTheory.Chapter3.EnrichedModel.TrivialFibrationArrows
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter1.EnrichedDiagramModels
import HigherToposTheory.Chapter1.EnrichedDiagramQuillenPostcomposition

/-!
# The localized mapping cylinder

[HTT Lemma A.3.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=911), April 2017,
printed pp. 893–894. Let `S` be an excellent model category, `f : C ⟶ D` a functor of
`S`-enriched categories, `M` its categorical mapping cylinder and `j : M ⟶ D` the retraction.
Let `W` be a family of morphisms of `M` which `j` sends to identities and which contains
`c ⟶ f c` for every `c`. Then `M[W⁻¹] ⟶ D` is a weak equivalence
(`IsExcellentModelCategory.weakEquivalence_cylinderLocalization`).

The source embeds the target of a functor in a combinatorial `S`-enriched model category and
uses the rectification of diagrams there (A.3.4.6, A.3.4.11, A.3.4.12). The proof here uses
only strict diagrams in `S`. Put `N = M[W⁻¹]`, with `J : M ⟶ N`, `s : D ⟶ M` the inclusion,
`s' = s ≫ J` and `r : N ⟶ D` the extension of `j`.

* The arrows `m ⟶ j m` form a strict transformation from `1` to `j ≫ s`, and `J` sends them to
  equivalences. For a fibrant replacement `q : N ⟶ N'` and an object `b` of `D`, let `H` be the
  diagram `y ↦ N'(q s' b, q y)` in `S`. Then `J ≫ H ⟶ j ≫ s ≫ J ≫ H` is a natural weak
  equivalence of diagrams with fibrant values.
* Its path fibration `P`, for the projective model structure on diagrams, has natural trivial
  fibrations to both diagrams. Hence both have the same class in `hCat_S`, as functors to a small
  full subcategory of `S` (`toHoEnrichedCat_map_eq_of_trivialFibration`,
  `exists_toHoEnrichedCat_map_eq`).
* By HTT Proposition A.3.5.5, `J` is an epimorphism in `hCat_S`, so `H` and `r ≫ s' ≫ H` have
  the same class. Evaluation at the identity shows that `H` is a split monomorphism in `hS` on
  the mapping objects `N(s' b, y)`. So `r` is a monomorphism there. Since `s' ≫ r = 1`, both
  `r` and `s'` are isomorphisms in `hS` on the mapping objects from `s' b` to `s' b'`.
* Every object of `N` is equivalent to an object `s' b`. So `s'` is a weak equivalence, and `r`
  is one by two-out-of-three.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory MonoidalClosed.enrichedOrdinaryCategorySelf

section HomotopicMonomorphisms

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]

/-- The functor is a monomorphism in the homotopy category of `V` on the mapping object
from `x` to `y`. -/
private def HoMono {C D : EnrichedCat.{w, u, w} V} (F : C ⟶ D) (x y : C) : Prop :=
  Mono ((weakEquivalences V).Q.map (F.map x y))

private theorem HoMono.of_comp {C D E : EnrichedCat.{w, u, w} V} {F : C ⟶ D} {G : D ⟶ E}
    {x y : C} (h : HoMono (F ≫ G) x y) : HoMono F x y := by
  have h' : Mono ((weakEquivalences V).Q.map (F.map x y ≫ G.map (F.obj x) (F.obj y))) := h
  rw [Functor.map_comp] at h'
  exact mono_of_mono _ ((weakEquivalences V).Q.map (G.map (F.obj x) (F.obj y)))

private theorem HoMono.comp {C D E : EnrichedCat.{w, u, w} V} {F : C ⟶ D} {G : D ⟶ E}
    {x y : C} (h : HoMono F x y) (h' : HoMono G (F.obj x) (F.obj y)) : HoMono (F ≫ G) x y := by
  have : Mono ((weakEquivalences V).Q.map (F.map x y)) := h
  have : Mono ((weakEquivalences V).Q.map (G.map (F.obj x) (F.obj y))) := h'
  change Mono ((weakEquivalences V).Q.map (F.map x y ≫ G.map (F.obj x) (F.obj y)))
  rw [Functor.map_comp]
  infer_instance

private theorem hoMono_of_weakEquivalence {C D : EnrichedCat.{w, u, w} V} (F : C ⟶ D) (x y : C)
    [WeakEquivalence (F.map x y)] : HoMono F x y := by
  have : IsIso ((weakEquivalences V).Q.map (F.map x y)) :=
    (weakEquivalence_iff_localization_isIso _).1 inferInstance
  exact inferInstanceAs (Mono ((weakEquivalences V).Q.map (F.map x y)))

private theorem HoMono.of_comp_left {C D E : EnrichedCat.{w, u, w} V} {F : C ⟶ D} {G : D ⟶ E}
    {x y : C} [WeakEquivalence (F.map x y)] (h : HoMono (F ≫ G) x y) :
    HoMono G (F.obj x) (F.obj y) := by
  have : IsIso ((weakEquivalences V).Q.map (F.map x y)) :=
    (weakEquivalence_iff_localization_isIso _).1 inferInstance
  have h' : Mono ((weakEquivalences V).Q.map (F.map x y ≫ G.map (F.obj x) (F.obj y))) := h
  rw [Functor.map_comp] at h'
  have h'' := mono_comp (inv ((weakEquivalences V).Q.map (F.map x y)))
    ((weakEquivalences V).Q.map (F.map x y) ≫
      (weakEquivalences V).Q.map (G.map (F.obj x) (F.obj y)))
  rwa [IsIso.inv_hom_id_assoc] at h''

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w, u, w} V)]
  (hC : cofibrations (EnrichedCat.{w, u, w} V) = enrichedCofibrations V)
  (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
include hW in
private theorem weakEquivalence_map {C D : EnrichedCat.{w, u, w} V} (F : C ⟶ D)
    [WeakEquivalence F] (x y : C) : WeakEquivalence (F.map x y) :=
  (show enrichedWeakEquivalences V F from hW ▸ (weakEquivalence_iff F).1 inferInstance).1 x y

include hC hW in
private theorem HoMono.of_map_eq {C D : EnrichedCat.{w, u, w} V} {F G : C ⟶ D}
    (h : (toHoEnrichedCat V).map F = (toHoEnrichedCat V).map G) {x y : C} (hF : HoMono F x y) :
    HoMono G x y := by
  let L := toHoEnrichedCat V
  let R := factorizationData (cofibrations _) (trivialFibrations _) (initial.to C)
  have : Cofibration R.i := (cofibration_iff _).2 R.hi
  have : WeakEquivalence R.p := (weakEquivalence_iff _).2 R.hp.2
  have : IsCofibrant R.Z := (isCofibrant_iff_of_isInitial R.i initialIsInitial).2 inferInstance
  let S := factorizationData (trivialCofibrations _) (fibrations _) (terminal.from D)
  have : Fibration S.p := (fibration_iff _).2 S.hp
  have : WeakEquivalence S.i := (weakEquivalence_iff _).2 S.hi.2
  have : IsFibrant S.Z := (isFibrant_iff_of_isTerminal S.p terminalIsTerminal).2 inferInstance
  have hs : Function.Surjective R.p.obj := by
    refine ((enrichedCells_rlp_iff R.p).1 ?_).1
    have hp : (enrichedCofibrations V).rlp R.p := by
      rw [← hC, cofibrations_rlp]
      exact R.hp
    exact antitone_rlp (le_llp_rlp _) _ hp
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  have h' : L.map (R.p ≫ F ≫ S.i) = L.map (R.p ≫ G ≫ S.i) := by
    simp only [L.map_comp]
    rw [show L.map F = L.map G from h]
  obtain ⟨P, ⟨H⟩⟩ := (RightHomotopyRel.iff_map_eq L _ _).2 h'
  have := weakEquivalence_map hW R.p x y
  have h₀ : HoMono (H.h ≫ P.p₀) x y := by
    rw [H.h₀]
    have := weakEquivalence_map hW S.i (F.obj (R.p.obj x)) (F.obj (R.p.obj y))
    exact (hoMono_of_weakEquivalence R.p x y).comp (hF.comp (hoMono_of_weakEquivalence S.i _ _))
  have h₁ : HoMono (H.h ≫ P.p₁) x y := by
    have := weakEquivalence_map hW P.p₁ (H.h.obj x) (H.h.obj y)
    exact h₀.of_comp.comp (hoMono_of_weakEquivalence P.p₁ _ _)
  rw [H.h₁] at h₁
  exact h₁.of_comp_left.of_comp

end HomotopicMonomorphisms

section Rectification

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  [SymmetricCategory V] [ModelCategory V] (hV : IsExcellentModelCategory V)

open EnrichedFunctorCategory

private theorem isMonoidalModelCategory (hV : IsExcellentModelCategory V) :
    IsMonoidalModelCategory V where
  tensor := hV.isLeftQuillenBifunctor_tensor
  isCofibrant_unit := hV.allCofibrant _
  tensorLeft_isLeftAdjoint a := (ihom.adjunction a).isLeftAdjoint
  tensorRight_isLeftAdjoint a := ((ihom.adjunction a).ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight a)).isLeftAdjoint

include hV in
/-- The factorization of a transformation `β : X ⟶ Y` of diagrams with fibrant values through
its path fibration: natural trivial fibrations from one diagram `Z` to `X` and to `Y`. -/
private theorem exists_trivialFibration_span {M : EnrichedCat.{w, u, w} V}
    {X Y : EnrichedFunctorCategory V M V} (β : X ⟶ Y)
    (hX : ∀ x, IsFibrant (X.toEnrichedFunctor.obj x))
    (hY : ∀ x, IsFibrant (Y.toEnrichedFunctor.obj x))
    (hβ : ∀ x, WeakEquivalence (component β x)) :
    ∃ (Z : EnrichedFunctorCategory V M V) (p : Z ⟶ X) (q : Z ⟶ Y),
      (∀ x, Fibration (component p x) ∧ WeakEquivalence (component p x)) ∧
      ∀ x, Fibration (component q x) ∧ WeakEquivalence (component q x) := by
  have := hV.isLocallyPresentable
  have := isMonoidalModelCategory hV
  obtain ⟨I, A, B, i, J, _, _, hI, _, hJ⟩ := hV.exists_generators
  let T := selfEnrichedTensors V
  let S := selfEnrichedCotensors (S := V) IsMonoidalModelCategory.tensorRight_isLeftAdjoint
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff S).1
    ((isEnrichedModelCategory_self (S := V)).tensor T)
  obtain ⟨P, -, -, hw, hf, -⟩ :=
    exists_projectiveEnrichedDiagramModel (C := M) T S hV.allCofibrant hT (ofHoms i) J hI hJ
  let := P
  have fibrant (F : EnrichedFunctorCategory V M V)
      (hF : ∀ x, IsFibrant (F.toEnrichedFunctor.obj x)) : IsFibrant F := by
    rw [isFibrant_iff, fibration_iff, hf]
    intro x
    have := (T.freeEvaluationAdjunction (C := M) x).rightAdjoint_preservesLimits
    let t : IsTerminal ((⊤_ (EnrichedFunctorCategory V M V)).toEnrichedFunctor.obj x) :=
      terminalIsTerminal.isTerminalObj (evaluation x) _
    exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal _ t).1 (hF x))
  have := fibrant X hX
  have := fibrant Y hY
  let d := factorizationData (trivialCofibrations _) (fibrations _) (prod.lift (𝟙 X) β)
  have : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
  have : Fibration d.p := (fibration_iff _).2 d.hp
  have hβ' : WeakEquivalence β := by
    rw [weakEquivalence_iff, hw]
    exact fun x ↦ (weakEquivalence_iff _).1 (hβ x)
  have h₁ : d.i ≫ d.p ≫ prod.fst = 𝟙 X := by rw [d.fac_assoc, prod.lift_fst]
  have h₂ : d.i ≫ d.p ≫ prod.snd = β := by rw [d.fac_assoc, prod.lift_snd]
  have w₁ : WeakEquivalence (d.p ≫ prod.fst) := weakEquivalence_of_precomp_of_fac h₁
  have w₂ : WeakEquivalence (d.p ≫ prod.snd) := weakEquivalence_of_precomp_of_fac h₂
  have key {E F : EnrichedFunctorCategory V M V} (p : E ⟶ F) (h : Fibration p)
      (h' : WeakEquivalence p) (x : M) :
      Fibration (component p x) ∧ WeakEquivalence (component p x) := by
    rw [fibration_iff, hf] at h
    rw [weakEquivalence_iff, hw] at h'
    exact ⟨(fibration_iff _).2 (h x), (weakEquivalence_iff _).2 (h' x)⟩
  exact ⟨d.Z, d.p ≫ prod.fst, d.p ≫ prod.snd, key _ inferInstance w₁, key _ inferInstance w₂⟩

/-- A diagram `H` in `V`, as a functor to the full subcategory of `V` on the values of `H`
and on a further small family of objects. -/
def diagramToFull {N : EnrichedCat.{w, u, w} V} (H : EnrichedFunctor V N V) {κ : Type w}
    (P : κ → V) : N ⟶ selfFull (Sum.elim H.obj P) :=
  selfFullCorestrict H ≫ selfFullReindex (Sum.elim H.obj P) Sum.inl

variable [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w, u, w} V)]
  (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)

include hV hW in
/-- Let `H` be a diagram in `V` with fibrant values on an enriched category `N`, and let
`g, g' : M ⟶ N` be functors with a strict natural weak equivalence from `g ≫ H` to `g' ≫ H`.
Regard `H` as a functor to a small full subcategory of `V`. Then `g ≫ H` and `g' ≫ H` have
the same class in `hCat_S`. The path fibration of the transformation is a diagram with
natural trivial fibrations to both. -/
theorem exists_toHoEnrichedCat_map_eq {M N : EnrichedCat.{w, u, w} V}
    (H : EnrichedFunctor V N V) (hH : ∀ x, IsFibrant (H.obj x)) (g g' : M ⟶ N)
    (β : EnrichedFunctorCategory.of (EnrichedFunctor.comp V g H) ⟶
      EnrichedFunctorCategory.of (EnrichedFunctor.comp V g' H))
    (hβ : ∀ x, WeakEquivalence (component β x)) :
    ∃ P : M → V, (toHoEnrichedCat V).map (g ≫ diagramToFull H P) =
      (toHoEnrichedCat V).map (g' ≫ diagramToFull H P) := by
  obtain ⟨Z, p, q, hp, hq⟩ := exists_trivialFibration_span hV β (fun x ↦ hH (g.obj x))
    (fun x ↦ hH (g'.obj x)) hβ
  let P : M → V := Z.toEnrichedFunctor.obj
  let a := Sum.elim H.obj P
  let z : M ⟶ selfFull a := selfFullCorestrict Z.toEnrichedFunctor ≫ selfFullReindex a Sum.inr
  have key (k : M ⟶ N) (r : Z ⟶ EnrichedFunctorCategory.of (EnrichedFunctor.comp V k H))
      (hr : ∀ x, Fibration (component r x) ∧ WeakEquivalence (component r x)) :
      (toHoEnrichedCat V).map z = (toHoEnrichedCat V).map (k ≫ diagramToFull H P) := by
    refine toHoEnrichedCat_map_eq_of_trivialFibration hV.isLeftQuillenBifunctor_tensor hW
      (fun _ ↦ hV.allCofibrant _) z (k ≫ diagramToFull H P) (fun x ↦ component r x)
      (fun x ↦ (hr x).1) (fun x ↦ (hr x).2) fun x y ↦ ?_
    have h₁ : selfFullMap z x y = Z.toEnrichedFunctor.map x y := Category.comp_id _
    have h₂ : selfFullMap (k ≫ diagramToFull H P) x y =
        (EnrichedFunctor.comp V k H).map x y := whisker_eq _ (Category.comp_id _)
    exact (eq_whisker h₁ _).trans ((component_naturality r x y).trans (eq_whisker h₂ _).symm)
  exact ⟨P, (key g p hp).symm.trans (key g' q hq)⟩

end Rectification

section Corepresentable

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {C : Type*} [EnrichedCategory V C]

/-- The diagram in `V` corepresented by an object `d`. -/
def corepresentedDiagram (d : C) : EnrichedFunctor V C V where
  obj y := d ⟶[V] y
  map y z := MonoidalClosed.curry (eComp V d y z)
  map_id y := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    change _ = MonoidalClosed.uncurry (MonoidalClosed.id _)
    rw [MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry, ← cancel_epi (ρ_ _).inv,
      e_comp_id, Iso.inv_hom_id]
  map_comp x y z := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    change _ = MonoidalClosed.uncurry ((MonoidalClosed.curry _ ⊗ₘ MonoidalClosed.curry _) ≫
      MonoidalClosed.comp _ _ _)
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
      MonoidalClosed.compTranspose_eq]
    simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq]
    dsimp only [Functor.id_obj]
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
      e_assoc]

/-- Evaluation at the identity is a retraction of the action of the corepresented diagram. -/
theorem corepresentedDiagram_map_eval (d y : C) :
    MonoidalClosed.curry (eComp V d d y) ≫ (λ_ _).inv ≫ (eId V d ▷ _) ≫
      (ihom.ev (d ⟶[V] d)).app (d ⟶[V] y) = 𝟙 _ := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry, e_id_comp]

end Corepresentable

section Postcomposition

open Functor.LaxMonoidal in
private theorem eHomWhiskerLeft_homotopyArrow {V : Type*} [Category* V] [MonoidalCategory V]
    {H : Type*} [Category* H] [MonoidalCategory H] (L : V ⥤ H) [L.LaxMonoidal]
    {C : Type*} [EnrichedCategory V C] (x : C) {y z : C} (e : 𝟙_ V ⟶ (y ⟶[V] z)) :
    eHomWhiskerLeft H (homotopyObject L x) (homotopyArrow L e) =
      L.map ((ρ_ (x ⟶[V] y)).inv ≫ (_ ◁ e) ≫ eComp V x y z) := by
  change (ρ_ (L.obj (x ⟶[V] y))).inv ≫ (L.obj (x ⟶[V] y) ◁ (ε L ≫ L.map e)) ≫
    μ L _ _ ≫ L.map (eComp V x y z) = _
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
    right_unitality_inv_assoc, L.map_comp, L.map_comp]

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

/-- Postcomposition with an equivalence of an enriched category is a weak equivalence of
mapping objects. -/
theorem IsEnrichedEquivalence.weakEquivalence_postcomp {C : Type*} [EnrichedCategory V C]
    (x : C) {y z : C} {e : 𝟙_ V ⟶ (y ⟶[V] z)}
    (he : IsEnrichedEquivalence (homotopyBase V) e) :
    WeakEquivalence ((ρ_ (x ⟶[V] y)).inv ≫ (_ ◁ e) ≫ eComp V x y z) := by
  let L := homotopyBase V
  let f := homotopyArrow L e
  let x' := homotopyObject L x
  have : IsIso f := he
  have h : IsIso (eHomWhiskerLeft (localizedBase V) x' f) := by
    refine ⟨eHomWhiskerLeft (localizedBase V) x' (inv f), ?_, ?_⟩
    · rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id]
    · rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id]
  refine (weakEquivalence_iff_localization_isIso _).2 ?_
  rw [eHomWhiskerLeft_homotopyArrow] at h
  exact h

end Postcomposition

section EssentialSurjectivity

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

/-- The enriched category on a set of objects all of whose mapping objects are terminal. -/
private def terminalHomCategory [HasTerminal V] (X : Type w) : EnrichedCat.{w, u, w} V where
  α := X
  str :=
    { Hom := fun _ _ ↦ ⊤_ V
      id := fun _ ↦ terminal.from _
      comp := fun _ _ _ ↦ terminal.from _
      id_comp := fun _ _ ↦ terminalIsTerminal.hom_ext _ _
      comp_id := fun _ _ ↦ terminalIsTerminal.hom_ext _ _
      assoc := fun _ _ _ _ ↦ terminalIsTerminal.hom_ext _ _ }

private def toTerminalHomCategory [HasTerminal V] {C : EnrichedCat.{w, u, w} V} {X : Type w}
    (f : C → X) : C ⟶ terminalHomCategory (V := V) X where
  obj := f
  map _ _ := terminal.from _
  map_id _ := terminalIsTerminal.hom_ext _ _
  map_comp _ _ _ := terminalIsTerminal.hom_ext _ _

private theorem toTerminalHomCategory_ext [HasTerminal V] {C : EnrichedCat.{w, u, w} V}
    {X : Type w} {F G : C ⟶ terminalHomCategory (V := V) X} (h : ∀ x, F.obj x = G.obj x) :
    F = G :=
  EnrichedFunctor.ext V h fun _ _ ↦ terminalIsTerminal.hom_ext _ _

variable [HasInitial V] [HasTerminal V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [HasPushouts (EnrichedCat.{w,u,w} V)]
  {E M : EnrichedCat.{w, u, w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ M))

/-- Every object of `M[W⁻¹]` comes from `M` or from an attached copy of `E`. -/
theorem enrichedLocalization_obj_induction {P : enrichedLocalization i ψ → Prop}
    (hM : ∀ m, P ((toEnrichedLocalization i ψ).obj m))
    (hE : ∀ w z, P ((enrichedLocalizationCell i ψ w).obj z)) (x : enrichedLocalization i ψ) :
    P x := by
  let F : enrichedLocalization i ψ ⟶ terminalHomCategory (V := V) (ULift.{w} Prop) :=
    toTerminalHomCategory fun x ↦ ⟨P x⟩
  let G : enrichedLocalization i ψ ⟶ terminalHomCategory (V := V) (ULift.{w} Prop) :=
    toTerminalHomCategory fun _ ↦ ⟨True⟩
  have h : F = G := enrichedLocalization_hom_ext
    (toTerminalHomCategory_ext fun m ↦ congrArg ULift.up (eq_true (hM m)))
    fun w ↦ toTerminalHomCategory_ext fun z ↦ congrArg ULift.up (eq_true (hE w z))
  have h' : (ULift.up (P x) : ULift.{w} Prop) = ⟨True⟩ :=
    congrArg (fun K : enrichedLocalization i ψ ⟶ terminalHomCategory (V := V) (ULift.{w} Prop) ↦
      K.obj x) h
  exact of_eq_true (congrArg ULift.down h')

end EssentialSurjectivity

section Cylinder

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  [SymmetricCategory V]

open EnrichedFunctorCategory

section Transformation

variable [HasInitial V] {C D N N' : EnrichedCat.{w, u, w} V} (F : C ⟶ D)
  (J : cylinder F ⟶ N) (q : N ⟶ N')

omit [MonoidalClosed V] [SymmetricCategory V] [HasInitial V] in
/-- Postcomposition of a graded transformation with an enriched functor. -/
private def gradedPostcomp {X Y Z : Type*} [EnrichedCategory V X] [EnrichedCategory V Y]
    [EnrichedCategory V Z] (K : EnrichedFunctor V Y Z) {A : Center V}
    {P Q : EnrichedFunctor V X Y} (f : GradedNatTrans A P Q) :
    GradedNatTrans A (P.comp V K) (Q.comp V K) where
  app x := f.app x ≫ K.map _ _
  naturality x y := by
    change (A.2.β (x ⟶[V] y)).hom ≫
        ((P.map x y ≫ K.map _ _) ⊗ₘ (f.app y ≫ K.map _ _)) ≫ eComp V _ _ _ =
      ((f.app x ≫ K.map _ _) ⊗ₘ (Q.map x y ≫ K.map _ _)) ≫ eComp V _ _ _
    rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
      ← K.map_comp, ← K.map_comp, reassoc_of% (f.naturality x y)]

omit [MonoidalClosed V] [SymmetricCategory V] [HasInitial V] in
private theorem graded_naturality {X Y : Type*} [EnrichedCategory V X] [Category* Y]
    [EnrichedOrdinaryCategory V Y] {P Q : EnrichedFunctor V X Y}
    (u : GradedNatTrans (𝟙_ (Center V)) P Q) (x y : X) :
    P.map x y ≫ eHomWhiskerLeft V (P.obj x) ((eHomEquiv V).symm (u.app y)) =
      Q.map x y ≫ eHomWhiskerRight V ((eHomEquiv V).symm (u.app x)) (Q.obj y) := by
  have h := whisker_eq (λ_ (x ⟶[V] y)).inv (u.naturality x y)
  simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom] at h
  erw [Category.assoc, Iso.inv_hom_id_assoc, rightUnitor_inv_comp_tensorHom_assoc,
    leftUnitor_inv_comp_tensorHom_assoc] at h
  have e (z : X) : eHomEquiv V ((eHomEquiv V).symm (u.app z)) = u.app z :=
    (eHomEquiv V).apply_symm_apply _
  simp only [eHomWhiskerLeft, eHomWhiskerRight, e]
  exact h

omit [SymmetricCategory V] [HasInitial V] in
private theorem unitor_uncurry_curry {X A B D Y : V} (a : 𝟙_ V ⟶ A) (b : A ⟶ B) (c : B ⟶ D)
    (g : X ⊗ D ⟶ Y) :
    (ρ_ X).inv ≫ MonoidalClosed.uncurry (a ≫ b ≫ c ≫ MonoidalClosed.curry g) =
      (ρ_ X).inv ≫ X ◁ ((a ≫ b) ≫ c) ≫ g := by
  rw [← Category.assoc b, ← Category.assoc a, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, Category.assoc]

/-- The arrow `m ⟶ j m` of the mapping cylinder: the canonical arrow `c ⟶ F c` for an object
of `C` and an identity for an object of `D`. -/
def cylinderUnit (m : cylinder F) :
    𝟙_ V ⟶ (m ⟶[V] (cylinderRetraction F ≫ cylinderSection F).obj m) :=
  (EnrichedMappingCylinder.collapseUnit F).app m

/-- The image of the arrow `m ⟶ j m` under a functor on the mapping cylinder. -/
def cylinderUnitImage (m : cylinder F) :
    𝟙_ V ⟶ (J.obj m ⟶[V] (cylinderRetraction F ≫ cylinderSection F ≫ J).obj m) :=
  cylinderUnit F m ≫ J.map _ _

/-- Postcomposition with the arrows `m ⟶ j m` on a diagram on the mapping cylinder. -/
private def cylinderDiagramUnit (K : EnrichedFunctor V (cylinder F) V) :
    of (EnrichedFunctor.comp V (EnrichedFunctor.id V _) K) ⟶
      of (EnrichedFunctor.comp V (cylinderRetraction F ≫ cylinderSection F) K) :=
  homOfOrdinaryComponents _
    (graded_naturality (gradedPostcomp K (EnrichedMappingCylinder.collapseUnit F)))

private theorem cylinderDiagramUnit_naturality (H : EnrichedFunctor V N V) (x y : cylinder F) :
    (of (EnrichedFunctor.comp V J H)).toEnrichedFunctor.map x y ≫ eHomWhiskerLeft V _
        (component (cylinderDiagramUnit F (EnrichedFunctor.comp V J H)) y) =
      (of (EnrichedFunctor.comp V (cylinderRetraction F ≫ cylinderSection F ≫ J)
        H)).toEnrichedFunctor.map x y ≫ eHomWhiskerRight V
          (component (cylinderDiagramUnit F (EnrichedFunctor.comp V J H)) x) _ := by
  have h := component_naturality (cylinderDiagramUnit F (EnrichedFunctor.comp V J H)) x y
  refine Eq.trans (eq_whisker ?_ _) (h.trans (eq_whisker ?_ _))
  · exact (Category.id_comp _).symm
  · exact (Category.assoc _ _ _).trans ((whisker_eq _ (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm)

/-- For a functor `J : M ⟶ N` on the mapping cylinder with retraction `j` and section `s`, and a
diagram `H` in `V` on `N`, postcomposition with the arrows `m ⟶ j m` is a strict transformation
from `J ≫ H` to `j ≫ s ≫ J ≫ H`. -/
private def cylinderTransformation (H : EnrichedFunctor V N V) :
    of (EnrichedFunctor.comp V J H) ⟶
      of (EnrichedFunctor.comp V (cylinderRetraction F ≫ cylinderSection F ≫ J) H) :=
  homOfOrdinaryComponents
    (fun m ↦ component (cylinderDiagramUnit F (EnrichedFunctor.comp V J H)) m)
    (cylinderDiagramUnit_naturality F J H)

private theorem component_cylinderTransformation (d : N') (m : cylinder F) :
    component (cylinderTransformation F J
      (EnrichedFunctor.comp V q (corepresentedDiagram d))) m =
      (ρ_ (d ⟶[V] q.obj (J.obj m))).inv ≫ (_ ◁ (cylinderUnitImage F J m ≫ q.map _ _)) ≫
        eComp V d (q.obj (J.obj m))
          (q.obj ((cylinderRetraction F ≫ cylinderSection F ≫ J).obj m)) := by
  have h₁ (K : EnrichedFunctor V (cylinder F) V) : component (cylinderDiagramUnit F K) m =
    (eHomEquiv V).symm (cylinderUnit F m ≫ K.map _ _) :=
    component_homOfOrdinaryComponents _ _ m
  refine (component_homOfOrdinaryComponents _
    (cylinderDiagramUnit_naturality F J _) m).trans ((h₁ _).trans ?_)
  exact unitor_uncurry_curry (cylinderUnit F m) (J.map _ _) (q.map _ _) (eComp V d _ _)

end Transformation

variable [ModelCategory V] (hV : IsExcellentModelCategory V)
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w, u, w} V)]
  (hC : cofibrations (EnrichedCat.{w, u, w} V) = enrichedCofibrations V)
  (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)
  (hProper : IsLeftProper (EnrichedCat.{w, u, w} V)) (hInvert : EnrichedInvertibility (V := V))
  (hLF : ∀ A : EnrichedCat.{w, u, w} V, IsFibrant A → IsLocallyFibrant V A)
  {C D E : EnrichedCat.{w, u, w} V} (F : C ⟶ D) (i : walkingArrow (𝟙_ V) ⟶ E)
  (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
  [Cofibration i] [WeakEquivalence e] [IsCofibrant (walkingArrow.{w} (𝟙_ V))]
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ cylinder F)) (d : W → D)
  (hj : ∀ w, ψ w ≫ cylinderRetraction F = identityEdge (d w))
  (hb : ∀ c, ∃ w, ψ w = cylinderEdge F c)

omit [Cofibration i] [IsCofibrant (walkingArrow.{w} (𝟙_ V))] in
include hW he hb in
private theorem isEnrichedEquivalence_cylinderUnitImage (m : cylinder F) :
    IsEnrichedEquivalence (homotopyBase V)
      (cylinderUnitImage F (toEnrichedLocalization i ψ) m) := by
  rcases m with c | b
  · obtain ⟨w, hw⟩ := hb c
    have h := isIso_localizedClassifiedEdge_toEnrichedLocalization i ψ hW e he w
    rw [hw] at h
    exact (isEnrichedEquivalence_iff_localizedClassifiedEdge _).2 h
  · exact (isEnrichedEquivalence_eId (L := homotopyBase V)
      (EnrichedMappingCylinder.target F b)).map (toEnrichedLocalization i ψ)

include hV hC hW hProper hInvert hLF he hj hb in
private theorem weakEquivalence_section_map (b b' : D) :
    WeakEquivalence ((cylinderSection F ≫ toEnrichedLocalization i ψ).map b b') := by
  let L := toHoEnrichedCat V
  let J := toEnrichedLocalization i ψ
  let r := retractionLocalization (i := i) (ψ := ψ) e he (cylinderRetraction F) d hj
  let s' := cylinderSection F ≫ J
  have hJr : J ≫ r = cylinderRetraction F := toEnrichedLocalization_retractionLocalization _ _ _ _ _
  have hs' : s' ≫ r = 𝟙 D := by rw [Category.assoc, hJr, cylinderSection_retraction]
  have : Epi (L.map J) :=
    epi_toHoEnrichedCat_map_toEnrichedLocalization hW hProper hInvert i e he ψ
  let S := factorizationData (trivialCofibrations _) (fibrations _)
    (terminal.from (enrichedLocalization i ψ))
  let q := S.i
  have : Fibration S.p := (fibration_iff _).2 S.hp
  have : WeakEquivalence q := (weakEquivalence_iff _).2 S.hi.2
  have hS : IsLocallyFibrant V S.Z :=
    hLF _ ((isFibrant_iff_of_isTerminal S.p terminalIsTerminal).2 inferInstance)
  let H := EnrichedFunctor.comp V q (corepresentedDiagram (q.obj (s'.obj b)))
  obtain ⟨P, hP⟩ := exists_toHoEnrichedCat_map_eq hV hW H (fun x ↦ hS _ _) J
    (cylinderRetraction F ≫ cylinderSection F ≫ J)
    (cylinderTransformation F J H) fun m ↦ by
      rw [component_cylinderTransformation]
      exact ((isEnrichedEquivalence_cylinderUnitImage hW F i e he ψ hb m).map
        q).weakEquivalence_postcomp _
  have hG : L.map (diagramToFull H P) = L.map (r ≫ s' ≫ diagramToFull H P) := by
    rw [← cancel_epi (L.map J), ← L.map_comp, ← L.map_comp, reassoc_of% hJr]
    simpa only [s', Category.assoc] using hP
  have hm : HoMono (diagramToFull H P) (s'.obj b) (s'.obj b') := by
    have hq := weakEquivalence_map hW q (s'.obj b) (s'.obj b')
    have : IsIso ((weakEquivalences V).Q.map (q.map (s'.obj b) (s'.obj b'))) :=
      (weakEquivalence_iff_localization_isIso _).1 hq
    have : IsSplitMono (MonoidalClosed.curry
        (eComp V (q.obj (s'.obj b)) (q.obj (s'.obj b)) (q.obj (s'.obj b')))) :=
      ⟨⟨_, corepresentedDiagram_map_eval _ _⟩⟩
    have h : (diagramToFull H P).map (s'.obj b) (s'.obj b') =
      q.map (s'.obj b) (s'.obj b') ≫ MonoidalClosed.curry
        (eComp V (q.obj (s'.obj b)) (q.obj (s'.obj b)) (q.obj (s'.obj b'))) := Category.comp_id _
    have h' := (congrArg (weakEquivalences V).Q.map h).trans ((weakEquivalences V).Q.map_comp _ _)
    have hc : Mono ((weakEquivalences V).Q.map (q.map (s'.obj b) (s'.obj b')) ≫
      (weakEquivalences V).Q.map (MonoidalClosed.curry
        (eComp V (q.obj (s'.obj b)) (q.obj (s'.obj b)) (q.obj (s'.obj b'))))) := inferInstance
    change Mono ((weakEquivalences V).Q.map ((diagramToFull H P).map (s'.obj b) (s'.obj b')))
    exact (congrArg Mono h').mpr hc
  have hr : HoMono r (s'.obj b) (s'.obj b') := (hm.of_map_eq hC hW hG).of_comp
  have : Mono ((weakEquivalences V).Q.map (r.map (s'.obj b) (s'.obj b'))) := hr
  have h₁ : WeakEquivalence ((s' ≫ r).map b b') := by
    rw [hs']
    exact inferInstanceAs (WeakEquivalence (𝟙 (b ⟶[V] b')))
  have h₂ : IsIso ((weakEquivalences V).Q.map (s'.map b b') ≫
      (weakEquivalences V).Q.map (r.map (s'.obj b) (s'.obj b'))) := by
    rw [← Functor.map_comp]
    exact (weakEquivalence_iff_localization_isIso _).1 h₁
  have : IsSplitEpi ((weakEquivalences V).Q.map (r.map (s'.obj b) (s'.obj b'))) :=
    ⟨⟨inv ((weakEquivalences V).Q.map (s'.map b b') ≫
      (weakEquivalences V).Q.map (r.map (s'.obj b) (s'.obj b'))) ≫
        (weakEquivalences V).Q.map (s'.map b b'), by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
  have : IsIso ((weakEquivalences V).Q.map (r.map (s'.obj b) (s'.obj b'))) :=
    isIso_of_mono_of_isSplitEpi _
  exact (weakEquivalence_iff_localization_isIso _).2 (IsIso.of_isIso_comp_right _
    ((weakEquivalences V).Q.map (r.map (s'.obj b) (s'.obj b'))))

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] [MonoidalClosed V]
  [SymmetricCategory V] in
include hW in
/-- An enriched weak equivalence reflects isomorphisms of the homotopy category. -/
private theorem nonempty_iso_of_obj_eq {A B : EnrichedCat.{w, u, w} V} (p : A ⟶ B)
    [WeakEquivalence p] {x y : A} (h : p.obj x = p.obj y) :
    Nonempty (homotopyObject (homotopyBase V) x ≅ homotopyObject (homotopyBase V) y) := by
  have hp : enrichedWeakEquivalences V p := by
    rw [← hW]
    exact (weakEquivalence_iff p).1 inferInstance
  have := isEquivalence_forgetHo p hp
  let a : (forgetHo p).obj (homotopyObject (homotopyBase V) x) ≅
    (forgetHo p).obj (homotopyObject (homotopyBase V) y) := eqToIso h
  exact ⟨(forgetHo p).preimageIso a⟩

omit [Cofibration i] [IsCofibrant (walkingArrow.{w} (𝟙_ V))] in
include hW he hb in
/-- Every object of the localized mapping cylinder is equivalent to an object of the target. -/
private theorem exists_iso_section (x : enrichedLocalization i ψ) :
    ∃ b : D, Nonempty (homotopyObject (homotopyBase V)
      ((cylinderSection F ≫ toEnrichedLocalization i ψ).obj b) ≅
        homotopyObject (homotopyBase V) x) := by
  let J := toEnrichedLocalization i ψ
  have hM (m : cylinder F) : ∃ b : D, Nonempty (homotopyObject (homotopyBase V)
      ((cylinderSection F ≫ J).obj b) ≅ homotopyObject (homotopyBase V) (J.obj m)) := by
    have : IsIso (homotopyArrow (homotopyBase V) (cylinderUnitImage F J m)) :=
      isEnrichedEquivalence_cylinderUnitImage hW F i e he ψ hb m
    exact ⟨(cylinderRetraction F).obj m,
      ⟨(asIso (homotopyArrow (homotopyBase V) (cylinderUnitImage F J m))).symm⟩⟩
  refine enrichedLocalization_obj_induction i ψ (P := fun x ↦ ∃ b : D, Nonempty
    (homotopyObject (homotopyBase V) ((cylinderSection F ≫ J).obj b) ≅
      homotopyObject (homotopyBase V) x)) hM (fun w z ↦ ?_) x
  have hz : ∃ t, e.obj (i.obj t) = e.obj z := by
    have h (t) : e.obj (i.obj t) = (walkingArrowToIsomorphism V).obj t :=
      congrArg (fun K : walkingArrow (𝟙_ V) ⟶ walkingIsomorphism V ↦ K.obj t) he
    rcases walkingIsomorphism_obj_eq (V := V) (e.obj z) with hz | hz
    · exact ⟨WalkingArrow.Obj.source, (h _).trans hz.symm⟩
    · exact ⟨WalkingArrow.Obj.target, (h _).trans hz.symm⟩
  obtain ⟨t, ht⟩ := hz
  obtain ⟨a⟩ := nonempty_iso_of_obj_eq hW e ht
  obtain ⟨b, ⟨k⟩⟩ := hM ((ψ w).obj t)
  have hc : J.obj ((ψ w).obj t) = (enrichedLocalizationCell i ψ w).obj (i.obj t) :=
    (congrArg (fun K : walkingArrow (𝟙_ V) ⟶ enrichedLocalization i ψ ↦ K.obj t)
      (enrichedLocalizationCell_condition i ψ w)).symm
  let a' : homotopyObject (homotopyBase V) ((enrichedLocalizationCell i ψ w).obj (i.obj t)) ≅
      homotopyObject (homotopyBase V) ((enrichedLocalizationCell i ψ w).obj z) :=
    (forgetHo (enrichedLocalizationCell i ψ w)).mapIso a
  exact ⟨b, ⟨k ≪≫ eqToIso (congrArg (homotopyObject (homotopyBase V)) hc) ≪≫ a'⟩⟩

include hV hC hW hProper hInvert hLF he hj hb in
private theorem weakEquivalence_section :
    WeakEquivalence (cylinderSection F ≫ toEnrichedLocalization i ψ) := by
  rw [weakEquivalence_iff, hW]
  refine ⟨weakEquivalence_section_map hV hC hW hProper hInvert hLF F i e he ψ d hj hb,
    ⟨fun x ↦ ?_⟩⟩
  obtain ⟨b, h⟩ := exists_iso_section hW F i e he ψ hb x
  exact ⟨homotopyObject (homotopyBase V) b, h⟩

end Cylinder

/-- Small coproducts of categories enriched in an excellent model category exist. -/
theorem IsExcellentModelCategory.hasCoproducts_enrichedCat {V : Type u} [Category.{w} V]
    [MonoidalCategory V] [SymmetricCategory V] [ModelCategory V]
    (h : IsExcellentModelCategory V) : HasCoproducts.{w} (EnrichedCat.{w, u, w} V) := by
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have : IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} V) :=
    EnrichedCocompleteness.locallyPresentable
  infer_instance

/-- HTT Lemma A.3.5.6. Let `S` be an excellent model category, `F : C ⟶ D` a functor of
`S`-enriched categories and `M` its categorical mapping cylinder, with the canonical retraction
`j : M ⟶ D`. Let `W` be a family of morphisms of `M` which `j` sends to identities and which
contains the canonical morphism `c ⟶ F c` for every object `c` of `C`. Then the extension
`M[W⁻¹] ⟶ D` of `j` is a weak equivalence of `S`-enriched categories. -/
theorem IsExcellentModelCategory.weakEquivalence_cylinderLocalization {V : Type u}
    [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V] [SymmetricCategory V]
    [ModelCategory V] (h : IsExcellentModelCategory V)
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    [(weakEquivalences V).IsMonoidal] [HasCoproducts.{w} (EnrichedCat.{w, u, w} V)] :
    letI := h.enrichedModel
    ∀ {C D E : EnrichedCat.{w, u, w} V} (F : C ⟶ D) (i : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
      [Cofibration i] [WeakEquivalence e] {W : Type w}
      (ψ : W → (walkingArrow (𝟙_ V) ⟶ cylinder F)) (d : W → D)
      (hj : ∀ w, ψ w ≫ cylinderRetraction F = identityEdge (d w))
      (_ : ∀ c, ∃ w, ψ w = cylinderEdge F c),
      WeakEquivalence (retractionLocalization (i := i) (ψ := ψ) e he
        (cylinderRetraction F) d hj) := by
  let := h.enrichedModel
  intro C D E F i e he _ _ W ψ d hj hb
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have := h.allCofibrant (𝟙_ V)
  obtain ⟨I, A, B, k, _, _, hI, _⟩ := h.exists_generators
  have : IsCofibrant (walkingArrow.{w} (𝟙_ V)) := isCofibrant_walkingArrow_unit k hI
    (h.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations k hI).symm)
  have := weakEquivalence_section h h.enrichedModel_cofibrations h.enrichedModel_weakEquivalences
    h.enrichedModel_isLeftProper h.enrichedModel_enrichedInvertibility
    h.isLocallyFibrant_of_isFibrant F i e he ψ d hj hb
  refine weakEquivalence_of_precomp_of_fac (f := cylinderSection F ≫ toEnrichedLocalization i ψ)
    (fg := 𝟙 D) ?_
  rw [Category.assoc, toEnrichedLocalization_retractionLocalization, cylinderSection_retraction]

/-- The equality behind HTT Lemma A.3.5.6. A functor `g` on the mapping cylinder which carries
the family `W` to equivalences has the same class in `hCat_S` as its composite with the
retraction and the inclusion of the target. -/
theorem IsExcellentModelCategory.toHoEnrichedCat_map_cylinderRetraction {V : Type u}
    [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V] [SymmetricCategory V]
    [ModelCategory V] (h : IsExcellentModelCategory V)
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    [(weakEquivalences V).IsMonoidal] :
    letI := h.enrichedModel
    ∀ {C D A : EnrichedCat.{w, u, w} V} (F : C ⟶ D) (g : cylinder F ⟶ A)
      (_ : ∀ c, IsIso (localizedClassifiedEdge (cylinderEdge F c ≫ g))),
      (toHoEnrichedCat V).map (cylinderRetraction F ≫ cylinderSection F ≫ g) =
        (toHoEnrichedCat V).map g := by
  let := h.enrichedModel
  intro C D A F g hg
  have := h.hasCoproducts_enrichedCat
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have := h.allCofibrant (𝟙_ V)
  obtain ⟨I, A, B, k, _, _, hI, _⟩ := h.exists_generators
  have : IsCofibrant (walkingArrow.{w} (𝟙_ V)) := isCofibrant_walkingArrow_unit k hI
    (h.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations k hI).symm)
  let S := factorizationData (cofibrations _) (trivialFibrations _) (walkingArrowToIsomorphism V)
  have : Cofibration S.i := (cofibration_iff _).2 S.hi
  have : WeakEquivalence S.p := (weakEquivalence_iff _).2 S.hp.2
  exact (weakEquivalence_retractionLocalization_iff h.enrichedModel_weakEquivalences
    h.enrichedModel_isLeftProper h.enrichedModel_enrichedInvertibility S.i S.p S.fac
    (cylinderEdge F) (cylinderRetraction F) F.obj (cylinderEdge_retraction F) (cylinderSection F)
    (cylinderSection_retraction F)).1 (h.weakEquivalence_cylinderLocalization F S.i S.p S.fac
      (cylinderEdge F) F.obj (cylinderEdge_retraction F) fun c ↦ ⟨c, rfl⟩) g hg

end

end HigherToposTheory.EnrichedModel
