module

public import HigherToposTheory.Chapter1.HomotopyRepresenters

/-!
# Why the mapping-space comparisons must be natural

Between any two objects the discrete hom space is countably infinite, but
arrows carry lengths that add on composition. A round trip between different
objects cannot have length zero. Thus objectwise *homeomorphisms*, not just
objectwise bijections on components, can give a false conclusion.
-/

@[expose] public noncomputable section
open CategoryTheory Opposite HigherToposTheory.HomotopyRepresenters
open scoped Topology
namespace HomotopyRepresenterExamples

structure Stage where
  level : ℕ

abbrev Length (x y : Stage) := { n : ℕ // x.level ≤ y.level + n }

instance : Category Stage where
  Hom := Length
  id x := ⟨0, by simp⟩
  comp f g := ⟨f.1 + g.1, by have := f.2; have := g.2; omega⟩
  id_comp f := Subtype.ext (Nat.zero_add f.1)
  comp_id f := Subtype.ext (Nat.add_zero f.1)
  assoc f g h := Subtype.ext (Nat.add_assoc f.1 g.1 h.1)

def lengths (x y : Stage) : (x ⟶ y) ≃ ℕ where
  toFun f := f.1 - (x.level - y.level)
  invFun n := ⟨n + (x.level - y.level), by omega⟩
  left_inv f := Subtype.ext (by change f.1 - (x.level - y.level) + (x.level - y.level) = f.1; have := f.2; omega)
  right_inv n := by dsimp; omega

/-- Every probe gives a homeomorphism of actual discrete mapping spaces. -/
def pointwiseHomeo (z x y : Stage) :
    (TopCat.discrete.obj (z ⟶ x)) ≃ₜ (TopCat.discrete.obj (z ⟶ y)) :=
  TopCat.homeoOfIso (TopCat.discrete.mapIso ((lengths z x).trans (lengths z y).symm).toIso)

/-- The two specified objects cannot be homotopy equivalent in this discrete enrichment. -/
theorem noIso : ¬ Nonempty ((⟨0⟩ : Stage) ≅ ⟨1⟩) := by
  rintro ⟨e⟩
  have hl := congrArg Subtype.val e.hom_inv_id
  change e.hom.val + e.inv.val = 0 at hl
  have hh := e.inv.property
  change 1 ≤ 0 + e.inv.val at hh
  omega

/-- In particular no arrangement, even a zigzag, of natural pointwise weak
equivalences exists between the two representable mapping-space presheaves. -/
theorem noNaturalWeakZigzag :
    ¬ WeakZigzag (yoneda.obj (⟨0⟩ : Stage) ⋙ TopCat.discrete)
      (yoneda.obj (⟨1⟩ : Stage) ⋙ TopCat.discrete) := by
  intro h
  let e (x : Stage) : probes (𝟭 Stage) x ≅ (yoneda.obj x ⋙ TopCat.discrete) ⋙ components :=
    NatIso.ofComponents (fun i => discreteComponents.app ((yoneda.obj x).obj i)) (fun _ => rfl)
  exact noIso (limit_representers_iso (𝟭 Stage) (e ⟨0⟩) (e ⟨1⟩) h)

/-- Two objects joined by length-one arrows. Endomorphism spaces are the
closed interval; off-diagonal spaces are singletons. Composition is maximum. -/
inductive Gate | left | right
  deriving DecidableEq

abbrev Cost (x y : Gate) := {t : unitInterval // x = y ∨ t = 1}

def topCost (x y : Gate) : Cost x y := ⟨1, Or.inr rfl⟩

/-- Cost is composed by taking the greater of the two arrow lengths. -/
instance : Category Gate where
  Hom := Cost
  id x := ⟨0, Or.inl rfl⟩
  comp f g := ⟨max f.val g.val, by
    rcases f.property with h | h <;> rcases g.property with j | j
    · exact Or.inl (h.trans j)
    · exact Or.inr (by rw [j]; exact max_eq_right (show f.val ≤ (1 : unitInterval) from le_top))
    · exact Or.inr (by rw [h]; exact max_eq_left (show g.val ≤ (1 : unitInterval) from le_top))
    · exact Or.inr (by rw [h, j, max_self])⟩
  id_comp f := Subtype.ext (max_eq_right (unitInterval.nonneg _))
  comp_id f := Subtype.ext (max_eq_left (unitInterval.nonneg _))
  assoc f g h := Subtype.ext (max_assoc _ _ _)

instance (x y : Gate) : TopologicalSpace (x ⟶ y) := inferInstanceAs (TopologicalSpace (Cost x y))

/-- A map between the two different objects necessarily has length one. -/
theorem noStrictGateIso : ¬ Nonempty (Gate.left ≅ Gate.right) := by
  rintro ⟨e⟩
  have h1 : e.hom.val = 1 := e.hom.property.resolve_left (by decide)
  have h2 := congrArg (fun f : Gate.left ⟶ Gate.left => f.val) e.hom_inv_id
  change max e.hom.val e.inv.val = 0 at h2
  rw [h1, max_eq_left (show e.inv.val ≤ (1 : unitInterval) from le_top)] at h2
  exact one_ne_zero h2

def convexPath {x y : Gate} (p q : x ⟶ y) (t : unitInterval) : x ⟶ y :=
  ⟨Set.Icc.convexComb p.val q.val t, by
    by_cases h : x = y
    · exact Or.inl h
    · exact Or.inr (by rw [p.property.resolve_left h, q.property.resolve_left h, Set.Icc.convexComb_eq])⟩

theorem convexPath_continuous {x y : Gate} :
    Continuous (fun z : (x ⟶ y) × (x ⟶ y) × unitInterval => convexPath z.1 z.2.1 z.2.2) :=
  Continuous.subtype_mk (Set.Icc.continuous_convexComb_prod.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))) _

theorem gateJoined {x y : Gate} (p q : x ⟶ y) : Joined p q :=
  ⟨⟨⟨fun t => convexPath p q t, convexPath_continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩,
    Subtype.ext (Set.Icc.convexComb_zero _ _), Subtype.ext (Set.Icc.convexComb_one _ _)⟩⟩

open scoped unitInterval

/-- The interpolation is relative to the basepoint on the cubical boundary. -/
theorem gateGroupSubsingleton {x y : Gate} (p : x ⟶ y) (n : ℕ) :
    Subsingleton (π_ (n+1) (x ⟶ y) p) := by
  constructor
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply Quotient.sound
  exact ⟨{
    toFun := fun t => convexPath (a t.2) (b t.2) t.1
    continuous_toFun := convexPath_continuous.comp
      ((a.val.continuous.comp continuous_snd).prodMk
        ((b.val.continuous.comp continuous_snd).prodMk continuous_fst))
    map_zero_left := fun t => Subtype.ext (Set.Icc.convexComb_zero _ _)
    map_one_left := fun t => Subtype.ext (Set.Icc.convexComb_one _ _)
    prop' := by
      intro t s hs
      change convexPath (a s) (b s) t = a s
      rw [GenLoop.boundary a s hs, GenLoop.boundary b s hs]
      exact Subtype.ext (Set.Icc.convexComb_eq _ _) }⟩

theorem allGateMapsWeak {a b c d : Gate} (f : C((a ⟶ b), (c ⟶ d))) :
    HigherToposTheory.IsWeakHomotopyEquivalence f := by
  let pathc (x y : Gate) : PathConnectedSpace (x ⟶ y) := ⟨⟨topCost x y⟩, gateJoined⟩
  have := pathc a b
  have := pathc c d
  have : Nonempty (ZerothHomotopy (a ⟶ b)) := ⟨.mk (topCost a b)⟩
  constructor
  · exact Function.bijective_of_subsingleton' _
  · intro p n
    have := gateGroupSubsingleton p n
    have := gateGroupSubsingleton (f p) n
    exact Function.bijective_of_subsingleton' _

def gateQ : Gate ⥤ Discrete Unit := (Functor.const Gate).obj ⟨()⟩

instance : gateQ.Full where
  map_surjective {x y} _ := ⟨topCost x y, Subsingleton.elim _ _⟩

theorem gateQ_not_faithful : ¬ gateQ.Faithful := by
  intro h
  have e := gateQ.map_injective (X := Gate.left) (Y := Gate.left)
    (a₁ := 𝟙 _) (a₂ := topCost _ _) (Subsingleton.elim _ _)
  exact zero_ne_one (congrArg (fun f : Gate.left ⟶ Gate.left => f.val) e)

/-- The original composition is jointly continuous in the two actual
mapping-space variables, not just well-defined on components. -/
theorem gateComposition_continuous (x y z : Gate) :
    Continuous (fun p : (x ⟶ y) × (y ⟶ z) => p.1 ≫ p.2) :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).max (continuous_subtype_val.comp continuous_snd)) _

theorem gatePost {x y : Gate} (k : x ⟶ y) (z : Gate) :
    Continuous (fun f : z ⟶ x => f ≫ k) :=
  Continuous.subtype_mk (continuous_subtype_val.max continuous_const) _

theorem gatePre {x y : Gate} (k : x ⟶ y) (z : Gate) :
    Continuous (fun f : y ⟶ z => k ≫ f) :=
  Continuous.subtype_mk (continuous_const.max continuous_subtype_val) _

def gateComparison : contravariantHoms Gate.left (fun k => gatePre k _) ⟶
    contravariantHoms Gate.right (fun k => gatePre k _) where
  app x := TopCat.ofHom (ContinuousMap.const _ (topCost x.unop Gate.right))
  naturality {x y} k := by
    ext f
    apply Subtype.ext
    exact (max_eq_right (le_top)).symm

/-- A genuinely non-injective natural weak comparison, at the given test
object. It does not become a natural isomorphism of topological spaces. -/
theorem gateComparison_not_injective :
    ¬ Function.Injective (gateComparison.app (op Gate.left)) := by
  intro h
  have e := h (a₁ := 𝟙 Gate.left) (a₂ := topCost Gate.left Gate.left) rfl
  exact zero_ne_one (congrArg (fun f : Gate.left ⟶ Gate.left => f.val) e)

/-- The comparison identifies the *quotient* objects; it does not assert a
strict inverse between the original objects (see noStrictGateIso). -/
theorem gateQuotientIso : Nonempty (gateQ.obj Gate.left ≅ gateQ.obj Gate.right) :=
  limit_iso_of_common_comparison gateQ (fun f g => ⟨fun _ => gateJoined f g, fun _ => Subsingleton.elim _ _⟩)
    Gate.left Gate.right (fun k => gatePre k _) (fun k => gatePre k _) _
    (.rel _ _ ⟨gateComparison, fun _ => allGateMapsWeak _⟩) (.refl _)

/-- In the opposite variance the comparison sends every test arrow to the
length-one arrow by precomposition with the original cross-object arrow. -/
def gateCoComparison : covariantHoms Gate.right (fun k => gatePost k _) ⟶
    covariantHoms Gate.left (fun k => gatePost k _) where
  app x := TopCat.ofHom (ContinuousMap.const _ (topCost Gate.left x))
  naturality {x y} k := by
    ext f
    apply Subtype.ext
    exact (max_eq_left (show k.val ≤ (1 : unitInterval) from le_top)).symm

theorem gateCoQuotientIso : Nonempty (gateQ.obj Gate.right ≅ gateQ.obj Gate.left) :=
  colimit_iso_of_common_comparison gateQ (fun f g => ⟨fun _ => gateJoined f g, fun _ => Subsingleton.elim _ _⟩)
    Gate.right Gate.left (fun k => gatePost k _) (fun k => gatePost k _) _
    (.rel _ _ ⟨gateCoComparison, fun _ => allGateMapsWeak _⟩) (.refl _)

end HomotopyRepresenterExamples
