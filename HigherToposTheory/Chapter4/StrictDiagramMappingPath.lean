module

public import HigherToposTheory.Chapter1.EnrichedModelCategories
import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
import HigherToposTheory.Chapter1.SimplicialHomotopyColimitRealization
import HigherToposTheory.Chapter2.HomotopicMorphisms

/-!
# Mapping paths for strict diagrams

Cotensoring with the simplicial interval gives a strict graph factorization
for maps whose target diagram is pointwise fibrant. Pullbacks and products
are taken in the ordinary functor category.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.StrictDiagramMappingPath

universe u v w j k

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {A : Type v} [Category.{w} A] [EnrichedOrdinaryCategory SSet.{u} A]
  [ModelCategory A]

private abbrev zero : SSet.{u} := (Δ[0] : SSet.{u})
private abbrev interval : SSet.{u} := (Δ[1] : SSet.{u})
private abbrev first : zero.{u} ⟶ interval.{u} := stdSimplex.δ (1 : Fin 2)
private abbrev last : zero.{u} ⟶ interval.{u} := stdSimplex.δ (0 : Fin 2)

variable (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A)

private abbrev cot := R.cotensorBifunctor T

private def pointIso : (cot T R).obj (op zero.{u}) ≅ 𝟭 A := by
  let S := SimplicialTensorCotensor.ofEnriched T R
  let e : T.tensorBifunctor.flip.obj zero.{u} ≅ 𝟭 A :=
    NatIso.ofComponents (S.tensorPointIso) (fun f ↦
      SimplicialHomotopyColimitRealization.tensorPointIso_hom_naturality S f)
  exact ((R.tensorCotensorBifunctorAdjunction T).adj zero.{u}).ofNatIsoLeft e
    |>.rightAdjointUniq (Adjunction.id (C := A))

private abbrev paths := (cot T R).obj (op interval.{u})

private def endpoint (i : zero.{u} ⟶ interval.{u}) : paths T R ⟶ 𝟭 A :=
  (cot T R).map i.op ≫ (pointIso T R).hom

private def constantPath : 𝟭 A ⟶ paths T R :=
  (pointIso T R).inv ≫ (cot T R).map (SSet.stdSimplex.isTerminalObj₀.from interval.{u}).op

omit [ModelCategory A] in
private theorem constantPath_endpoint (i : zero.{u} ⟶ interval.{u}) :
    constantPath T R ≫ endpoint T R i = 𝟙 _ := by
  unfold constantPath endpoint
  rw [Category.assoc, ← Category.assoc ((cot T R).map _), ← CategoryTheory.Functor.map_comp,
    ← op_comp, SSet.stdSimplex.isTerminalObj₀.hom_ext (i ≫ _) (𝟙 _), op_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

private theorem cotensor_restrict (hT : T.IsModelCompatible)
    {K L : SSet.{u}} (a : K ⟶ L) (ha : cofibrations SSet.{u} a) (Y : A) [IsFibrant Y] :
    fibrations A (((cot T R).map a.op).app Y) ∧
      (weakEquivalences SSet.{u} a → weakEquivalences A (((cot T R).map a.op).app Y)) := by
  let (K : SSet.{u}) : ((cot T R).obj (op K)).IsRightAdjoint :=
    ((R.tensorCotensorBifunctorAdjunction T).adj K).isRightAdjoint
  let P := Functor.PullbackObjObj.ofIsTerminal (cot T R) a (terminal.from Y) terminalIsTerminal
  obtain ⟨hf, hw⟩ := hT.cotensor_fibration R a (terminal.from Y) P ha (mem_fibrations _)
  exact ⟨hf, fun h ↦ hw (Or.inl h)⟩

private theorem endpoint_trivialFibration (hT : T.IsModelCompatible) (Y : A) [IsFibrant Y] :
    trivialFibrations A ((endpoint T R first.{u}).app Y) := by
  have hmono : Mono first.{u} := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have h := cotensor_restrict T R hT first.{u}
    ((SSet.modelCategoryQuillen.cofibration_iff _).2 hmono |>.1) Y
  have hweak : weakEquivalences SSet.{u} first.{u} :=
    simplicialGeometricWeakEquivalences_stdSimplex _
  let e := pointIso T R
  change trivialFibrations A (((cot T R).map first.{u}.op).app Y ≫ e.hom.app Y)
  exact (trivialFibrations A).comp_mem _ _ ⟨h.1, h.2 hweak⟩
    ((trivialFibrations A).of_isIso _)

private abbrev pairShape : SSet.{u} := zero.{u} ⨿ zero.{u}
private abbrev edgeBoundary : pairShape.{u} ⟶ interval.{u} := coprod.desc first.{u} last.{u}

private theorem mono_edgeBoundary : Mono edgeBoundary.{u} := by
  let x : interval.{u} _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  let y : interval.{u} _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  have hxy : x ≠ y := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (SSet.stdSimplex.obj₀Equiv.symm.injective h)
  let m : pairShape.{u} ⟶ zero.{u} ⊗ interval.{u} :=
    coprod.desc (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x))
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const y))
  let : Mono m := mono_coprod_desc_const_endpoints _ _ hxy
  let pr := CartesianMonoidalCategory.snd zero.{u} interval.{u}
  have : Mono pr := ⟨fun a b h ↦ CartesianMonoidalCategory.hom_ext _ _
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) h⟩
  have h : edgeBoundary.{u} = m ≫ pr := by
    apply coprod.hom_ext
    · simp only [edgeBoundary, coprod.inl_desc, m, coprod.inl_desc_assoc,
        pr, CartesianMonoidalCategory.lift_snd, first, stdSimplex.δ_one_eq_const, x]
    · simp only [edgeBoundary, coprod.inr_desc, m, coprod.inr_desc_assoc,
        pr, CartesianMonoidalCategory.lift_snd, last, stdSimplex.δ_zero_eq_const, y]
  rw [h]
  infer_instance

omit [ModelCategory A] in
private theorem restrict_homEquiv (Y : A) {K L : SSet.{u}} (a : K ⟶ L) {X : A}
    (f : X ⟶ R.cotensor Y L) :
    R.homEquiv Y K (op X) (f ≫ ((cot T R).map a.op).app Y).op =
      a ≫ R.homEquiv Y L (op X) f.op := by
  rw [R.homEquiv_apply, R.homEquiv_apply, Quiver.Hom.unop_op, Quiver.Hom.unop_op,
    eHomWhiskerRight_comp, ← Category.assoc, R.counit_cotensorBifunctor_map, Category.assoc]

private def cotensorPairLimit (Y : A) :
    IsLimit (BinaryFan.mk
      (((cot T R).map (coprod.inl : zero.{u} ⟶ pairShape.{u}).op).app Y)
      (((cot T R).map (coprod.inr : zero.{u} ⟶ pairShape.{u}).op).app Y)) := by
  let a₀ : zero.{u} ⟶ pairShape.{u} := coprod.inl
  let a₁ : zero.{u} ⟶ pairShape.{u} := coprod.inr
  let d {X : A} (f g : X ⟶ R.cotensor Y zero.{u}) : X ⟶ R.cotensor Y pairShape.{u} :=
    ((R.homEquiv Y pairShape.{u} (op X)).symm
      (coprod.desc (R.homEquiv Y zero.{u} (op X) f.op)
        (R.homEquiv Y zero.{u} (op X) g.op))).unop
  refine BinaryFan.IsLimit.mk _ (fun f g ↦ d f g) ?_ ?_ ?_
  · intro X f g
    apply Quiver.Hom.op_inj
    apply (R.homEquiv Y zero.{u} (op X)).injective
    change X ⟶ R.cotensor Y zero.{u} at f g
    change R.homEquiv Y zero.{u} (op X) (d f g ≫ ((cot T R).map a₀.op).app Y).op = _
    rw [restrict_homEquiv T R]
    dsimp only [d]
    rw [Quiver.Hom.op_unop, Equiv.apply_symm_apply]
    exact coprod.inl_desc _ _
  · intro X f g
    apply Quiver.Hom.op_inj
    apply (R.homEquiv Y zero.{u} (op X)).injective
    change X ⟶ R.cotensor Y zero.{u} at f g
    change R.homEquiv Y zero.{u} (op X) (d f g ≫ ((cot T R).map a₁.op).app Y).op = _
    rw [restrict_homEquiv T R]
    dsimp only [d]
    rw [Quiver.Hom.op_unop, Equiv.apply_symm_apply]
    exact coprod.inr_desc _ _
  · intro X f g m h₁ h₂
    change X ⟶ R.cotensor Y zero.{u} at f g
    change X ⟶ R.cotensor Y pairShape.{u} at m
    change m ≫ ((cot T R).map (coprod.inl : zero.{u} ⟶ pairShape.{u}).op).app Y = f at h₁
    change m ≫ ((cot T R).map (coprod.inr : zero.{u} ⟶ pairShape.{u}).op).app Y = g at h₂
    apply Quiver.Hom.op_inj
    apply (R.homEquiv Y pairShape.{u} (op X)).injective
    dsimp only [d]
    rw [Quiver.Hom.op_unop, Equiv.apply_symm_apply]
    apply coprod.hom_ext
    · rw [coprod.inl_desc, ← restrict_homEquiv T R, h₁]
    · rw [coprod.inr_desc, ← restrict_homEquiv T R, h₂]

private theorem endpoints_fibration (hT : T.IsModelCompatible) (Y : A) [IsFibrant Y] :
    Fibration (prod.lift ((endpoint T R first.{u}).app Y) ((endpoint T R last.{u}).app Y)) := by
  let a₀ : zero.{u} ⟶ pairShape.{u} := coprod.inl
  let a₁ : zero.{u} ⟶ pairShape.{u} := coprod.inr
  let Z := ((cot T R).obj (op zero.{u})).obj Y
  let L := cotensorPairLimit T R Y
  let p : R.cotensor Y pairShape.{u} ⟶ Z ⨯ Z :=
    prod.lift (((cot T R).map a₀.op).app Y) (((cot T R).map a₁.op).app Y)
  let ep : Z ≅ Y := (pointIso T R).app Y
  let e₀ := L.conePointUniqueUpToIso (prodIsProd Z Z)
  let e : ((cot T R).obj (op pairShape.{u})).obj Y ≅ Y ⨯ Y :=
    e₀ ≪≫ prod.mapIso ep ep
  have he₀ : e₀.hom = p := by
    apply prod.hom_ext
    · simp only [p, prod.lift_fst]
      exact L.conePointUniqueUpToIso_hom_comp (prodIsProd Z Z) ⟨WalkingPair.left⟩
    · simp only [p, prod.lift_snd]
      exact L.conePointUniqueUpToIso_hom_comp (prodIsProd Z Z) ⟨WalkingPair.right⟩
  have eh : e.hom = p ≫ prod.map ep.hom ep.hom := by
    change e₀.hom ≫ prod.map ep.hom ep.hom = _
    rw [he₀]
  let f := ((cot T R).map edgeBoundary.{u}.op).app Y
  have h : f ≫ e.hom = prod.lift ((endpoint T R first.{u}).app Y) ((endpoint T R last.{u}).app Y) := by
    apply prod.hom_ext
    · refine (show (f ≫ e.hom) ≫ prod.fst = (endpoint T R first.{u}).app Y by
          simp only [eh, Category.assoc, prod.map_fst, p, prod.lift_fst_assoc]
          change (((cot T R).map edgeBoundary.{u}.op).app Y) ≫
            ((cot T R).map (coprod.inl : zero.{u} ⟶ pairShape.{u}).op).app Y ≫ ep.hom =
            ((cot T R).map first.{u}.op).app Y ≫ ep.hom
          rw [← Category.assoc, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp,
            ← op_comp, coprod.inl_desc]).trans (prod.lift_fst _ _).symm
    · refine (show (f ≫ e.hom) ≫ prod.snd = (endpoint T R last.{u}).app Y by
          simp only [eh, Category.assoc, prod.map_snd, p, prod.lift_snd_assoc]
          change (((cot T R).map edgeBoundary.{u}.op).app Y) ≫
            ((cot T R).map (coprod.inr : zero.{u} ⟶ pairShape.{u}).op).app Y ≫ ep.hom =
            ((cot T R).map last.{u}.op).app Y ≫ ep.hom
          rw [← Category.assoc, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp,
            ← op_comp, coprod.inr_desc]).trans (prod.lift_snd _ _).symm
  let : Mono edgeBoundary.{u} := mono_edgeBoundary
  let : Fibration f := (fibration_iff _).2 (cotensor_restrict T R hT edgeBoundary.{u}
    ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance |>.1) Y).1
  rw [← h]
  infer_instance

/-- A mapping-path factorization retains a section of its first projection
and tests the fibration condition on the simultaneous endpoint map. -/
structure GraphFactorization {J : Type j} [Category.{k} J] {Q Y : J ⥤ A} (q : Q ⟶ Y) where
  middle : J ⥤ A
  unit : Q ⟶ middle
  endpoints : middle ⟶ Q ⨯ Y
  fac : unit ≫ endpoints = prod.lift (𝟙 Q) q
  first_trivialFibration : ∀ j, trivialFibrations A ((endpoints ≫ prod.fst).app j)
  fibration : ∀ j, Fibration (endpoints.app j)

/-- The strict mapping path is the pullback of the first endpoint along the
given natural transformation. -/
def mappingPathFactorization (R : EnrichedCotensors SSet.{u} A)
    {J : Type j} [Category.{k} J] (hT : T.IsModelCompatible) {Q Y : J ⥤ A} (q : Q ⟶ Y)
    (hY : ∀ j, IsFibrant (Y.obj j)) : GraphFactorization q := by
  let Z := Y ⋙ paths T R
  let r₀ : Z ⟶ Y := Functor.whiskerLeft Y (endpoint T R first.{u})
  let r₁ : Z ⟶ Y := Functor.whiskerLeft Y (endpoint T R last.{u})
  let s : Y ⟶ Z := Functor.whiskerLeft Y (constantPath T R)
  have hs₀ : s ≫ r₀ = 𝟙 Y := NatTrans.ext (funext fun j ↦
    NatTrans.congr_app (constantPath_endpoint T R first.{u}) (Y.obj j))
  have hs₁ : s ≫ r₁ = 𝟙 Y := NatTrans.ext (funext fun j ↦
    NatTrans.congr_app (constantPath_endpoint T R last.{u}) (Y.obj j))
  let P := pullback q r₀
  let i : Q ⟶ P := pullback.lift (𝟙 Q) (q ≫ s) (by simp [Category.assoc, hs₀])
  let p : P ⟶ Q ⨯ Y := prod.lift (pullback.fst _ _) (pullback.snd _ _ ≫ r₁)
  let d : Z ⟶ Y ⨯ Y := prod.lift r₀ r₁
  have hbig : IsPullback (pullback.snd q r₀) (p ≫ prod.fst) (d ≫ prod.fst) q := by
    simpa only [p, d, prod.lift_fst] using (IsPullback.of_hasPullback q r₀).flip
  have hbase : IsPullback (prod.map q (𝟙 Y)) prod.fst prod.fst q :=
    IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
      (fun c ↦ prod.lift c.snd (c.fst ≫ prod.snd))
      (fun c ↦ by
        apply prod.hom_ext
        · simp [c.condition]
        · simp)
      (fun c ↦ by simp)
      (fun c m h₁ h₂ ↦ by
        apply prod.hom_ext
        · simpa using h₂
        · simpa using congrArg (· ≫ prod.snd) h₁))
  have hsquare : IsPullback (pullback.snd q r₀) p d (prod.map q (𝟙 Y)) := by
    refine hbig.of_bot ?_ hbase
    apply prod.hom_ext
    · simpa only [Category.assoc, p, d, prod.lift_fst, prod.map_fst, prod.lift_fst_assoc]
        using (pullback.condition (f := q) (g := r₀)).symm
    · simp [p, d]
  refine ⟨P, i, p, ?_, ?_, ?_⟩
  · apply prod.hom_ext
    · simp [Category.assoc, i, p]
    · simp [Category.assoc, i, p, hs₁]
  · intro j
    let E := (CategoryTheory.evaluation _ A).obj j
    let _ := hY j
    have hp : p ≫ prod.fst = pullback.fst q r₀ := prod.lift_fst _ _
    rw [hp]
    exact (trivialFibrations A).of_isPullback ((IsPullback.of_hasPullback q r₀).flip.map E)
      (endpoint_trivialFibration T R hT (Y.obj j))
  · intro j
    let E := (CategoryTheory.evaluation _ A).obj j
    let _ := hY j
    have h : Fibration (d.app j) := by
      let e := asIso (prodComparison E Y Y)
      have hcomp : d.app j ≫ e.hom =
          prod.lift ((endpoint T R first.{u}).app (Y.obj j))
            ((endpoint T R last.{u}).app (Y.obj j)) := by
        apply prod.hom_ext
        · refine (show (d.app j ≫ e.hom) ≫ prod.fst = r₀.app j by
            simp only [e, asIso_hom, Category.assoc, prodComparison_fst]
            exact congrArg (fun α ↦ α.app j) (prod.lift_fst r₀ r₁)).trans (prod.lift_fst _ _).symm
        · refine (show (d.app j ≫ e.hom) ≫ prod.snd = r₁.app j by
            simp only [e, asIso_hom, Category.assoc, prodComparison_snd]
            exact congrArg (fun α ↦ α.app j) (prod.lift_snd r₀ r₁)).trans (prod.lift_snd _ _).symm
      have hd := endpoints_fibration T R hT (Y.obj j)
      rw [← hcomp] at hd
      let : Fibration (d.app j ≫ e.hom) := hd
      have hh : (d.app j ≫ e.hom) ≫ e.inv = d.app j := by simp
      rw [← hh]
      infer_instance
    exact (fibration_iff _).2 ((fibrations A).of_isPullback (hsquare.map E) h.1)

variable {J : Type j} [Category.{k} J] {Q Y : J ⥤ A} {q : Q ⟶ Y}

omit [EnrichedOrdinaryCategory SSet.{u} A] in
/-- The first endpoint strictly retracts the constant-path inclusion. -/
theorem GraphFactorization.unit_first (G : GraphFactorization q) :
    G.unit ≫ (G.endpoints ≫ prod.fst) = 𝟙 Q := by
  rw [← Category.assoc, G.fac, prod.lift_fst]

omit [EnrichedOrdinaryCategory SSet.{u} A] in
/-- The constant-path inclusion is a componentwise weak equivalence. -/
theorem GraphFactorization.unit_weakEquivalence (G : GraphFactorization q) (j : J) :
    WeakEquivalence (G.unit.app j) := by
  let := ((mem_trivialFibrations_iff _).1 (G.first_trivialFibration j)).2
  exact weakEquivalence_of_postcomp_of_fac (NatTrans.congr_app G.unit_first j)

omit [EnrichedOrdinaryCategory SSet.{u} A] in
/-- At each index the mapping-path object is fibrant exactly when the source
is fibrant. Its trivial-fibration projection has the constant-path section. -/
theorem GraphFactorization.isFibrant_middle_iff (G : GraphFactorization q) (j : J) :
    IsFibrant (G.middle.obj j) ↔ IsFibrant (Q.obj j) := by
  constructor
  · intro h
    let r : RetractArrow (terminal.from (Q.obj j)) (terminal.from (G.middle.obj j)) :=
      { i := Arrow.homMk (G.unit.app j) (𝟙 _) (terminalIsTerminal.hom_ext _ _)
        r := Arrow.homMk ((G.endpoints ≫ prod.fst).app j) (𝟙 _) (terminalIsTerminal.hom_ext _ _)
        retract := Arrow.hom_ext _ _ (NatTrans.congr_app G.unit_first j) (Category.id_comp _) }
    exact (fibration_iff _).2 ((fibrations A).of_retract r ((fibration_iff _).1 h))
  · intro h
    let := h
    let := ((mem_trivialFibrations_iff _).1 (G.first_trivialFibration j)).1
    exact isFibrant_of_fibration ((G.endpoints ≫ prod.fst).app j)

omit [EnrichedOrdinaryCategory SSet.{u} A] in
/-- Over a fibrant target value the last endpoint is a fibration exactly
when the source value is fibrant. -/
theorem GraphFactorization.last_fibration_iff (G : GraphFactorization q) (j : J)
    (hY : IsFibrant (Y.obj j)) :
    Fibration ((G.endpoints ≫ prod.snd).app j) ↔ IsFibrant (Q.obj j) := by
  constructor
  · intro hp
    let := hY
    let := hp
    exact (G.isFibrant_middle_iff j).1 (isFibrant_of_fibration ((G.endpoints ≫ prod.snd).app j))
  · intro hQ
    let := hQ
    let E := (CategoryTheory.evaluation J A).obj j
    let e := asIso (prodComparison E Q Y)
    have hs : Fibration ((prod.snd : Q ⨯ Y ⟶ Y).app j) := by
      change Fibration (E.map (prod.snd : Q ⨯ Y ⟶ Y))
      rw [← prodComparison_snd E Q Y]
      let : IsFibrant (E.obj Q) := hQ
      let : Fibration (prod.snd : E.obj Q ⨯ E.obj Y ⟶ E.obj Y) := inferInstance
      change Fibration (e.hom ≫ prod.snd)
      infer_instance
    let := hs
    let := G.fibration j
    change Fibration (G.endpoints.app j ≫ (prod.snd : Q ⨯ Y ⟶ Y).app j)
    infer_instance

/-- The graph of a strict natural transformation into a pointwise fibrant
diagram factors by a pointwise weak equivalence followed by a pointwise
fibration in the original model category. -/
theorem exists_graphFactorization (R : EnrichedCotensors SSet.{u} A)
    {J : Type j} [Category.{k} J] (hT : T.IsModelCompatible) {Q Y : J ⥤ A} (q : Q ⟶ Y)
    (hY : ∀ j, IsFibrant (Y.obj j)) :
    ∃ (P : J ⥤ A) (i : Q ⟶ P) (p : P ⟶ Q ⨯ Y),
      i ≫ p = prod.lift (𝟙 Q) q ∧
      (∀ j, WeakEquivalence (i.app j)) ∧ (∀ j, Fibration (p.app j)) := by
  let G := mappingPathFactorization T R hT q hY
  exact ⟨G.middle, G.unit, G.endpoints, G.fac, G.unit_weakEquivalence, G.fibration⟩

end

end HigherToposTheory.StrictDiagramMappingPath
