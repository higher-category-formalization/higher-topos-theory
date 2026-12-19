module

public import HigherToposTheory.Chapter3.MarkedMappingSimplexGluing
public import HigherToposTheory.Chapter3.MarkedOpposite

/-!
# The Cartesian mapping simplex and its covariant opposite

In the mapping simplex of HTT §3.2.2, a simplex over a base simplex lies in
the diagram fiber at its last vertex. Reversing the index and taking the
opposites of the fibers exchanges this model with the covariant mapping
simplex by reversing the base simplex.

Reference: April 9, 2017 edition, printed p. 179 (PDF p. 197).
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

public section

universe u

namespace HigherToposTheory

/-- The last vertex of a base simplex. -/
abbrev mappingSimplexLastVertex {m : SimplexCategory} {n : ℕ} (f : m ⟶ ⦋n⦌) :
    Fin (n + 1) := f.toOrderHom (Fin.last m.len)

/-- Restricting a base simplex moves its last vertex backwards. -/
def cartesianMappingSimplexLastVertexMap {n : ℕ} {m m' : SimplexCategoryᵒᵖ} (r : m ⟶ m')
    (f : m.unop ⟶ ⦋n⦌) :
    op (mappingSimplexLastVertex f) ⟶ op (mappingSimplexLastVertex (r.unop ≫ f)) :=
  (homOfLE (f.toOrderHom.monotone (Fin.le_last (r.unop.toOrderHom (Fin.last m'.unop.len))))).op

set_option backward.isDefEq.respectTransparency false in
/-- The printed Cartesian mapping simplex, with the fiber coordinate at the last vertex. -/
@[expose] def cartesianMappingSimplex {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) : SSet.{u} where
  obj m := Σ f : m.unop ⟶ ⦋n⦌, (D.obj (op (mappingSimplexLastVertex f))).obj m
  map {m m'} r := ↾fun ⟨f, x⟩ ↦
    ⟨r.unop ≫ f, (D.map (cartesianMappingSimplexLastVertexMap r f)).app m'
      ((D.obj _).map r x)⟩
  map_id m := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    refine Sigma.ext (Category.id_comp f) (heq_of_eq ?_)
    have h : cartesianMappingSimplexLastVertexMap (𝟙 m) f = 𝟙 _ := Subsingleton.elim _ _
    change (D.map (cartesianMappingSimplexLastVertexMap (𝟙 m) f)).app m
      ((D.obj _).map (𝟙 m) x) = x
    have hD := congrArg (fun a : D.obj (op (mappingSimplexLastVertex f)) ⟶
      D.obj (op (mappingSimplexLastVertex f)) ↦ a.app m)
      (D.map_id (op (mappingSimplexLastVertex f)))
    rw [h, hD, (D.obj _).map_id m]
    rfl
  map_comp {m m' m''} r s := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    refine Sigma.ext (Category.assoc s.unop r.unop f) (heq_of_eq ?_)
    let a := cartesianMappingSimplexLastVertexMap r f
    let b := cartesianMappingSimplexLastVertexMap s (r.unop ≫ f)
    have h : cartesianMappingSimplexLastVertexMap (r ≫ s) f = a ≫ b := Subsingleton.elim _ _
    change (D.map (cartesianMappingSimplexLastVertexMap (r ≫ s) f)).app m''
        ((D.obj _).map (r ≫ s) x) =
      (D.map b).app m'' ((D.obj _).map s ((D.map a).app m' ((D.obj _).map r x)))
    simp only [h, Functor.map_comp, NatTrans.comp_app, types_comp_apply]
    exact congrArg ((D.map b).app m'')
      (ConcreteCategory.congr_hom ((D.map a).naturality s) ((D.obj _).map r x))

/-- Projection to the actual base simplex. -/
@[expose] def cartesianMappingSimplexProjection {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) : cartesianMappingSimplex D ⟶ Δ[n] where
  app m := ↾fun x ↦ stdSimplex.objEquiv.symm x.1
  naturality {m m'} r := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    exact (stdSimplex.map_objEquiv_symm f r).symm

/-- The reversed index functor on a finite ordinal. -/
@[expose] def mappingSimplexReverse (n : ℕ) : Fin (n + 1) ⥤ (Fin (n + 1))ᵒᵖ where
  obj i := op i.rev
  map {_ _} f := (homOfLE (Fin.rev_le_rev.mpr (leOfHom f))).op

/-- Reverse the diagram and take the opposite of each simplicial fiber. -/
abbrev cartesianMappingSimplexCovariantDiagram {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) : Fin (n + 1) ⥤ SSet.{u} :=
  mappingSimplexReverse n ⋙ D ⋙ SSet.opFunctor

/-- The last vertex of a reversed base simplex is the reverse of its first vertex. -/
theorem mappingSimplexLastVertex_rev {m : SimplexCategory} {n : ℕ} (f : m ⟶ ⦋n⦌) :
    mappingSimplexLastVertex (SimplexCategory.rev.map f) = (f.toOrderHom 0).rev := by
  simp [mappingSimplexLastVertex, SimplexCategory.rev_map_apply]

/-- Reversing the first vertex gives the last vertex used by the printed fiber. -/
theorem mappingSimplexFirstVertex_rev {m : SimplexCategory} {n : ℕ} (f : m ⟶ ⦋n⦌) :
    ((SimplexCategory.rev.map f).toOrderHom 0).rev = mappingSimplexLastVertex f := by
  rw [SimplexCategory.rev_map_apply, Fin.rev_rev]
  simp [mappingSimplexLastVertex]

private abbrev reversedVertex {m : SimplexCategory} {n : ℕ} (f : m ⟶ ⦋n⦌) :
    op (mappingSimplexLastVertex f) =
      (mappingSimplexReverse n).obj ((SimplexCategory.rev.map f).toOrderHom 0) :=
  congrArg op (mappingSimplexFirstVertex_rev f).symm

private abbrev fiberCast {m : SimplexCategory} {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (f : m ⟶ ⦋n⦌) :
    (D.obj (op (mappingSimplexLastVertex f))).obj (op m) =
      (D.obj ((mappingSimplexReverse n).obj ((SimplexCategory.rev.map f).toOrderHom 0))).obj (op m) :=
  congrArg (fun i ↦ (D.obj i).obj (op m)) (reversedVertex f)

private def oppositeSimplexEquiv {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (m : SimplexCategoryᵒᵖ) :
    (cartesianMappingSimplex D).obj m ≃
      (covariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D)).op.obj m := by
  change (Σ f : m.unop ⟶ ⦋n⦌, (D.obj (op (mappingSimplexLastVertex f))).obj m) ≃
    (Σ f : m.unop ⟶ ⦋n⦌, (D.obj ((mappingSimplexReverse n).obj (f.toOrderHom 0))).obj m)
  exact Equiv.sigmaCongr (SimplexCategory.revEquivalence.fullyFaithfulFunctor.homEquiv)
    (fun f ↦ Equiv.cast (fiberCast D f))

private theorem app_map_fiberCast {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    {i i' j j' : (Fin (n + 1))ᵒᵖ} (hi : i = i') (hj : j = j')
    (a : i ⟶ j) (a' : i' ⟶ j') {m m' : SimplexCategoryᵒᵖ} (r : m ⟶ m')
    (x : (D.obj i).obj m) :
    cast (congrArg (fun k ↦ (D.obj k).obj m') hj) ((D.map a).app m' ((D.obj i).map r x)) =
      (D.map a').app m' ((D.obj i').map r (cast (congrArg (fun k ↦ (D.obj k).obj m) hi) x)) := by
  subst i' j'
  have : a' = a := Subsingleton.elim _ _
  subst a'
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The Cartesian mapping simplex is the opposite of the reversed covariant model. -/
def cartesianMappingSimplexOppositeIso {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    cartesianMappingSimplex D ≅ (covariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D)).op :=
  NatIso.ofComponents (fun m ↦ (oppositeSimplexEquiv D m).toIso) (by
    intro m m' r
    apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    let a := cartesianMappingSimplexLastVertexMap r f
    let b := (mappingSimplexReverse n).map
      (covariantMappingSimplexFirstVertexMap (SimplexCategory.rev.map r.unop).op
        (SimplexCategory.rev.map f))
    change (⟨SimplexCategory.rev.map (r.unop ≫ f),
      cast (fiberCast D (r.unop ≫ f)) ((D.map a).app m' ((D.obj _).map r x))⟩ :
      (Σ g : m'.unop ⟶ ⦋n⦌, (D.obj ((mappingSimplexReverse n).obj (g.toOrderHom 0))).obj m')) =
      ⟨SimplexCategory.rev.map r.unop ≫ SimplexCategory.rev.map f,
        (D.map b).app m' ((D.obj _).map (SimplexCategory.rev.map (SimplexCategory.rev.map r.unop)).op
          (cast (fiberCast D f) x))⟩
    -- Keep the codomain of the transition explicit while transporting its index.
    have hb : SimplexCategory.rev.map (r.unop ≫ f) =
        SimplexCategory.rev.map r.unop ≫ SimplexCategory.rev.map f :=
      SimplexCategory.rev.map_comp _ _
    refine Sigma.ext hb ?_
    rw [SimplexCategory.rev_map_rev_map]
    have hj := (reversedVertex (r.unop ≫ f)).trans
      (congrArg (fun g : m'.unop ⟶ ⦋n⦌ ↦ (mappingSimplexReverse n).obj (g.toOrderHom 0)) hb)
    have h := app_map_fiberCast D (reversedVertex f) hj a b r x
    exact (cast_heq (fiberCast D (r.unop ≫ f)) _).trans
      ((cast_heq (congrArg (fun k ↦ (D.obj k).obj m') hj) _).symm.trans (heq_of_eq h)))

/-- Base and fiber coordinates of the opposite comparison on each simplex. -/
theorem cartesianMappingSimplexOppositeIso_hom_app {m : SimplexCategoryᵒᵖ} {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (f : m.unop ⟶ ⦋n⦌)
    (x : (D.obj (op (mappingSimplexLastVertex f))).obj m) :
    SSet.opObjEquiv ((cartesianMappingSimplexOppositeIso D).hom.app m ⟨f, x⟩) =
      ⟨SimplexCategory.rev.map f, SSet.opObjEquiv.symm
        (cast (congrArg (fun i ↦ (D.obj (op i)).obj m) (mappingSimplexFirstVertex_rev f).symm) x)⟩ := by
  change SSet.opObjEquiv (oppositeSimplexEquiv D m ⟨f, x⟩) = _
  rfl

/-- The comparison commutes with the original projection after the standard-simplex reversal. -/
theorem cartesianMappingSimplexOppositeIso_projection {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    (cartesianMappingSimplexOppositeIso D).hom ≫
        SSet.opFunctor.map
          (covariantMappingSimplexProjection (cartesianMappingSimplexCovariantDiagram D)) ≫
        (stdSimplex.opIso ⦋n⦌).hom = cartesianMappingSimplexProjection D := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨f, x⟩
  change stdSimplex.opObjEquiv.{u} (SSet.opObjEquiv.symm
    (stdSimplex.objEquiv.{u}.symm (SimplexCategory.rev.map f))) = stdSimplex.objEquiv.{u}.symm f
  change stdSimplex.objEquiv.{u}.symm
    (SimplexCategory.rev.map (stdSimplex.objEquiv.{u}
      (stdSimplex.objEquiv.{u}.symm (SimplexCategory.rev.map f)))) = _
  rw [Equiv.apply_symm_apply, SimplexCategory.rev_map_rev_map]

/-- The literal restriction map keeps the fiber coordinate and postcomposes the base coordinate. -/
@[expose] def cartesianMappingSimplexMap {m n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    cartesianMappingSimplex (g.toOrderHom.toFunctor.op ⋙ D) ⟶ cartesianMappingSimplex D where
  app _ := ↾fun ⟨f, x⟩ ↦ ⟨f ≫ g, x⟩
  naturality {d d'} r := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    refine Sigma.ext (Category.assoc r.unop f g) (heq_of_eq ?_)
    have h : g.toOrderHom.toFunctor.op.map (cartesianMappingSimplexLastVertexMap r f) =
        cartesianMappingSimplexLastVertexMap r (f ≫ g) := Subsingleton.elim _ _
    change (D.map (g.toOrderHom.toFunctor.op.map (cartesianMappingSimplexLastVertexMap r f))).app d'
        ((D.obj _).map r x) =
      (D.map (cartesianMappingSimplexLastVertexMap r (f ≫ g))).app d' ((D.obj _).map r x)
    rw [h]
    rfl

/-- The printed restriction has the pullback universal property over the standard simplex. -/
theorem isPullback_cartesianMappingSimplexMap {m n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    IsPullback (cartesianMappingSimplexMap D g)
      (cartesianMappingSimplexProjection (g.toOrderHom.toFunctor.op ⋙ D))
      (cartesianMappingSimplexProjection D) (stdSimplex.map g) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    exact stdSimplex.objEquiv_symm_comp f g
  · rintro ⟨f, x⟩ ⟨f', x'⟩ ⟨h, h'⟩
    have hf : f = f' := stdSimplex.objEquiv.symm.injective h'
    subst f'
    change (⟨f ≫ g, x⟩ : (cartesianMappingSimplex D).obj d) = ⟨f ≫ g, x'⟩ at h
    exact Sigma.ext rfl (Sigma.mk.inj_iff.mp h).2
  · rintro ⟨f, x⟩ y h
    let f' := stdSimplex.objEquiv y
    have hf : f = f' ≫ g := stdSimplex.objEquiv.symm.injective (by
      rw [stdSimplex.objEquiv_symm_comp]
      exact h.trans (congrArg ((stdSimplex.map g).app d) (Equiv.symm_apply_apply _ _).symm))
    subst f
    exact ⟨⟨f', x⟩, rfl, Equiv.symm_apply_apply _ _⟩

private def cartesianMarkedSimplex {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (x : (cartesianMappingSimplex D) _⦋1⦌) : Prop :=
  x.2 ∈ (D.obj (op (mappingSimplexLastVertex x.1))).degenerate 1

/-- The marked edges of the printed model have degenerate last-fiber coordinate. -/
def cartesianMappingSimplexMarkedEdges {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    Set ((Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex D) :=
  {e | cartesianMarkedSimplex D (SSet.yonedaEquiv e)}

@[simp]
theorem cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (f : ⦋1⦌ ⟶ ⦋n⦌)
    (x : (D.obj (op (mappingSimplexLastVertex f))) _⦋1⦌) :
    SSet.yonedaEquiv.symm (⟨f, x⟩ : (cartesianMappingSimplex D) _⦋1⦌) ∈
      cartesianMappingSimplexMarkedEdges D ↔ x ∈ (D.obj (op (mappingSimplexLastVertex f))).degenerate 1 := by
  let E : ((Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex D) ≃ (cartesianMappingSimplex D) _⦋1⦌ :=
    SSet.yonedaEquiv
  exact Iff.of_eq (congrArg (cartesianMarkedSimplex D) (E.apply_symm_apply ⟨f, x⟩))

private theorem opObjEquiv_symm_mem_degenerate_one_iff (X : SSet.{u}) (x : X _⦋1⦌) :
    SSet.opObjEquiv.symm x ∈ X.op.degenerate 1 ↔ x ∈ X.degenerate 1 := by
  simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, y, h⟩
    refine ⟨i.rev, SSet.opObjEquiv y, SSet.opObjEquiv.symm.injective ?_⟩
    simpa only [SSet.op_σ] using h
  · rintro ⟨i, y, rfl⟩
    exact ⟨i.rev, SSet.opObjEquiv.symm y, by simp⟩

private theorem fiberCast_mem_degenerate_one_iff {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    {i j : Fin (n + 1)} (h : i = j) (x : (D.obj (op i)) _⦋1⦌) :
    cast (congrArg (fun k ↦ (D.obj (op k)) _⦋1⦌) h) x ∈ (D.obj (op j)).degenerate 1 ↔
      x ∈ (D.obj (op i)).degenerate 1 := by
  subst j
  rfl

/-- The original marking agrees with the opposite of the covariant marking. -/
theorem cartesianMappingSimplexOppositeIso_mem_marked_iff {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex D) :
    MarkedSSet.unopEdge (e ≫ (cartesianMappingSimplexOppositeIso D).hom) ∈
        covariantMappingSimplexMarkedEdges (cartesianMappingSimplexCovariantDiagram D) ↔
      e ∈ cartesianMappingSimplexMarkedEdges D := by
  let E : ((Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex D) ≃ (cartesianMappingSimplex D) _⦋1⦌ :=
    SSet.yonedaEquiv
  obtain ⟨⟨f, x⟩, rfl⟩ := E.symm.surjective e
  let e' := MarkedSSet.unopEdge (E.symm ⟨f, x⟩ ≫ (cartesianMappingSimplexOppositeIso D).hom)
  have h := MarkedSSet.yonedaEquiv_unopEdge (E.symm ⟨f, x⟩ ≫ (cartesianMappingSimplexOppositeIso D).hom)
  rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv (E.symm ⟨f, x⟩) = ⟨f, x⟩ from
    E.apply_symm_apply _, cartesianMappingSimplexOppositeIso_hom_app] at h
  change e' ∈ _ ↔ E.symm ⟨f, x⟩ ∈ _
  rw [← SSet.yonedaEquiv.symm_apply_apply e', show SSet.yonedaEquiv e' = _ from h,
    covariantMappingSimplexMarkedEdges_yonedaEquiv_symm,
    cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm]
  change SSet.opObjEquiv.symm
    (cast (congrArg (fun i ↦ (D.obj (op i)) _⦋1⦌) (mappingSimplexFirstVertex_rev f).symm) x) ∈
      (D.obj (op ((SimplexCategory.rev.map f).toOrderHom 0).rev)).op.degenerate 1 ↔ _
  rw [opObjEquiv_symm_mem_degenerate_one_iff]
  exact fiberCast_mem_degenerate_one_iff D (mappingSimplexFirstVertex_rev f).symm x

/-- The printed mapping simplex with its last-fiber marking. -/
@[expose] def markedCartesianMappingSimplex {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    MarkedSSet.{u} where
  obj := cartesianMappingSimplex D
  marked := cartesianMappingSimplexMarkedEdges D
  const_mem x := by
    apply (cartesianMappingSimplexOppositeIso_mem_marked_iff D _).1
    rw [SSet.const_comp, MarkedSSet.unopEdge_const]
    exact (MarkedSSet.markedCovariantMappingSimplex _).const_mem _

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the two models is an isomorphism of marked simplicial sets. -/
def markedCartesianMappingSimplexOppositeIso {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    markedCartesianMappingSimplex D ≅
      (MarkedSSet.markedCovariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D)).op where
  hom := ⟨(cartesianMappingSimplexOppositeIso D).hom,
    fun {_} h ↦ (cartesianMappingSimplexOppositeIso_mem_marked_iff D _).2 h⟩
  inv := ⟨(cartesianMappingSimplexOppositeIso D).inv, fun {e} h ↦ by
    apply (cartesianMappingSimplexOppositeIso_mem_marked_iff D
      (e ≫ (cartesianMappingSimplexOppositeIso D).inv)).1
    let q : (Δ[1] : SSet.{u}) ⟶
        (covariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D)).op := e
    change MarkedSSet.unopEdge ((q ≫ (cartesianMappingSimplexOppositeIso D).inv) ≫
      (cartesianMappingSimplexOppositeIso D).hom) ∈ _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact h⟩
  hom_inv_id := MarkedSSet.hom_ext (cartesianMappingSimplexOppositeIso D).hom_inv_id
  inv_hom_id := MarkedSSet.hom_ext (cartesianMappingSimplexOppositeIso D).inv_hom_id

@[simp]
theorem markedCartesianMappingSimplexOppositeIso_hom_hom {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    (markedCartesianMappingSimplexOppositeIso D).hom.hom = (cartesianMappingSimplexOppositeIso D).hom := by
  unfold markedCartesianMappingSimplexOppositeIso
  rfl

@[simp]
theorem markedCartesianMappingSimplexOppositeIso_inv_hom {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    (markedCartesianMappingSimplexOppositeIso D).inv.hom = (cartesianMappingSimplexOppositeIso D).inv := by
  unfold markedCartesianMappingSimplexOppositeIso
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The zero-dimensional printed mapping simplex is its sole diagram value. -/
noncomputable def cartesianMappingSimplexZeroIso (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) :
    cartesianMappingSimplex D ≅ D.obj (op 0) := by
  let pointSimplex (d : SimplexCategoryᵒᵖ) := SimplexCategory.const d.unop ⦋0⦌ 0
  let inclusion : D.obj (op 0) ⟶ cartesianMappingSimplex D :=
    { app d := ↾fun x ↦ ⟨pointSimplex d, x⟩
      naturality := by
        intro d d' r
        apply ConcreteCategory.hom_ext
        intro x
        refine Sigma.ext (SimplexCategory.eq_const_to_zero _).symm (heq_of_eq ?_)
        have h : cartesianMappingSimplexLastVertexMap r (pointSimplex d) = 𝟙 (op (0 : Fin 1)) :=
          Subsingleton.elim _ _
        change (D.obj (op 0)).map r x =
          (D.map (cartesianMappingSimplexLastVertexMap r (pointSimplex d))).app d'
            ((D.obj (op 0)).map r x)
        have hD := congrArg (fun a : D.obj (op 0) ⟶ D.obj (op 0) ↦ a.app d') (D.map_id (op 0))
        rw [h, hD]
        rfl }
  let : ∀ d, IsIso (inclusion.app d) := fun d ↦ (isIso_iff_bijective _).2
    ⟨fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2, by
      rintro ⟨f, x⟩
      have h : f = pointSimplex d := SimplexCategory.eq_const_to_zero f
      subst f
      exact ⟨x, rfl⟩⟩
  let : IsIso inclusion := NatIso.isIso_of_isIso_app inclusion
  exact (asIso inclusion).symm

/-- The inverse zero-dimensional comparison inserts the unique base simplex. -/
theorem cartesianMappingSimplexZeroIso_inv_app (D : (Fin 1)ᵒᵖ ⥤ SSet.{u})
    (d : SimplexCategoryᵒᵖ) (x : (D.obj (op 0)).obj d) :
    (cartesianMappingSimplexZeroIso D).inv.app d x =
      ⟨SimplexCategory.const d.unop ⦋0⦌ 0, x⟩ := by
  rfl

/-- The strict fiber of the printed projection over vertex `i` is its original diagram value. -/
noncomputable def cartesianMappingSimplexVertexFiberIso {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1)) :
    pullback (cartesianMappingSimplexProjection D) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
      ≅ D.obj (op i) :=
  (isPullback_cartesianMappingSimplexMap D (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).isoPullback.symm ≪≫
    cartesianMappingSimplexZeroIso ((SimplexCategory.const ⦋0⦌ ⦋n⦌ i).toOrderHom.toFunctor.op ⋙ D)

/-- The strict fiber comparison includes each simplex with its original fiber coordinate. -/
theorem cartesianMappingSimplexVertexFiberIso_inv_fst_app {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (x : (D.obj (op i)).obj d) :
    ((cartesianMappingSimplexVertexFiberIso D i).inv ≫ pullback.fst
      (cartesianMappingSimplexProjection D) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))).app d x =
      ⟨SimplexCategory.const d.unop ⦋n⦌ i, x⟩ := by
  let v := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  let h := isPullback_cartesianMappingSimplexMap D v
  let e := cartesianMappingSimplexZeroIso (v.toOrderHom.toFunctor.op ⋙ D)
  change ((e.inv ≫ h.isoPullback.hom) ≫ _).app d x = _
  rw [Category.assoc, h.isoPullback_hom_fst]
  rfl

end HigherToposTheory
