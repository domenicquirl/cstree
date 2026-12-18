use super::{TextRange, TextSize};

impl From<text_size::TextSize> for TextSize {
    #[inline]
    fn from(value: text_size::TextSize) -> Self {
        TextSize::from(u32::from(value))
    }
}

impl From<text_size::TextRange> for TextRange {
    #[inline]
    fn from(value: text_size::TextRange) -> Self {
        TextRange::new(value.start().into(), value.end().into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn from_text_size_crate() {
        let foreign_size = text_size::TextSize::from(7);
        let size = TextSize::from(foreign_size);
        assert_eq!(size, TextSize::from(7));

        let foreign_range = text_size::TextRange::new(text_size::TextSize::from(2), text_size::TextSize::from(5));
        let range = TextRange::from(foreign_range);
        assert_eq!(range, TextRange::new(TextSize::from(2), TextSize::from(5)));
    }
}
